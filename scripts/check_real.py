"""Build and kernel-check the analysis modules against an already cached Mathlib."""

from collections.abc import Mapping
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent.parent
ANALYSIS_DEPS = ROOT / "analysis-deps"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.33.1"
LEAN_VERSION = re.compile(r"\bversion\s+4\.33\.1(?=[\s,)]|$)")
MODULES = (
    "Analysis.RealExtremum",
    "Analysis.HiddenModel",
    "Analysis.HiddenSlice",
    "Analysis.HiddenCancellation",
    "Analysis.HiddenHits",
    "Analysis.HiddenGame",
    "Analysis.HiddenMarginals",
    "Analysis.HiddenShortProof",
    "Analysis.ZetaSlots",
    "Analysis.DiscreteHard",
    "Analysis.SlabGeometry",
    "Analysis.SlabCube",
    "Analysis.SlabMixture",
    "Analysis.SlabMoments",
    "Analysis.ZetaDerivative",
    "Analysis.ZetaJets",
    "Analysis.ZetaFormula",
    "Analysis.ZetaEquivalence",
    "Analysis.ZetaLimit",
    "Analysis.ZetaJetLimit",
    "Analysis.ZetaBridge",
    "Analysis.ContinuousHidden",
    "Analysis.B4Lower",
    "Analysis.B4Sample",
    "Analysis.B4Trade",
    "Analysis.B4Scale",
    "Analysis.B4CubeGeometry",
    "Analysis.B4CubeMixture",
    "Analysis.B4CubeData",
    "Analysis.B4UpperGrid",
    "Analysis.B4UpperParameters",
    "Analysis.B4Upper",
    "Analysis.B4Optimal",
    "Analysis.B5Base",
    "Analysis.B5Atoms",
    "Analysis.B5Parity",
    "Analysis.B5Projection",
    "Analysis.B5Sharp",
    "Analysis.B5Count",
    "Analysis.B5Inversion",
    "Analysis.B5Lower",
    "Analysis.B5Affine",
    "Analysis.B5Cut",
    "Analysis.B5Rigidity",
    "Analysis.B5Design",
    "Analysis.B5Fano",
    "Analysis.B5Exact",
    "Analysis.B6Base",
    "Analysis.B6Orders",
    "Analysis.B6Reference",
    "Analysis.B6Average",
    "Analysis.B6Concave",
    "Analysis.B6Perturb",
    "Analysis.B6Envelope",
    "Analysis.B6Exact",
    "Analysis.B6Limits",
    "Analysis.BinaryBase",
    "Analysis.BinaryMarginals",
    "Analysis.BinaryBasis",
    "Analysis.BinaryRobust",
    "Analysis.BinaryAffine",
    "Analysis.BinaryExact",
    "Analysis.AverageJet",
    "Analysis.AverageSupport",
    "Analysis.EndpointVolume",
    "Analysis.EndpointCheb",
    "Analysis.EndpointFactor",
    "Analysis.EndpointCoefficients",
    "Analysis.EndpointExpansion",
    "Analysis.EndpointRayleigh",
    "Analysis.EndpointHankel",
    "Analysis.EndpointCube",
    "Analysis.EndpointAttainment",
    "Analysis.EndpointTest",
    "Analysis.EndpointLayer",
    "Analysis.EndpointFinite",
    "Analysis.EndpointCutoff",
    "Analysis.EndpointBeta",
    "Analysis.EndpointWeighted",
    "Analysis.EndpointIntegral",
    "Analysis.A7Layer",
    "Analysis.A7Power",
    "Analysis.A7Packing",
    "Analysis.A7Moments",
    "Analysis.A7Variance",
    "Analysis.A7Cube",
    "Analysis.A7Cone",
    "Analysis.A7Mix",
    "Analysis.A7Equality",
    "Analysis.A7Trigger",
    "Analysis.A7Strict",
    "Analysis.A6Nets",
    "Analysis.A6Dyadic",
    "Analysis.A6Scale",
    "Analysis.A6Excess",
    "Analysis.A6Sample",
    "Analysis.A6Sweep",
    "Analysis.A6Cover",
    "Analysis.A6Bridge",
    "Analysis.A6Lattice",
    "Analysis.A6Hat",
    "Analysis.A6Product",
    "Analysis.A6Grid",
    "Analysis.A6Rate",
    "Analysis.A6Sharp",
    "Analysis.A5Threshold",
    "Analysis.A5Nodes",
    "Analysis.A5Inverse",
    "Analysis.A5Necessary",
    "Analysis.A5Mix",
    "Analysis.A5Exact",
    "Analysis.A5Integer",
    "Analysis.EndpointPhase",
    "Analysis.EndpointGeometry",
    "Analysis.EndpointEnvelope",
    "Analysis.EndpointExpMoments",
    "Analysis.EndpointScale",
    "Analysis.EndpointScaleLimit",
    "Analysis.EndpointPrincipal",
    "Analysis.EndpointOrders",
    "Analysis.EndpointLaplace",
    "Analysis.UpperProfile",
    "Analysis.UpperOrders",
    "Analysis.UpperPenalty",
    "Analysis.UpperCube",
    "Analysis.UpperTransfer",
    "Analysis.UpperWindow",
    "Analysis.UpperAllowance",
    "Analysis.UpperBarrier",
    "Analysis.UpperWidth",
    "Analysis.UpperLaw",
    "Analysis.LowerNodes",
    "Analysis.LowerRatio",
    "Analysis.LowerWeights",
    "Analysis.LowerAtoms",
    "Analysis.LowerRho",
    "Analysis.LowerTail",
    "Analysis.LowerTails",
    "Analysis.LowerLimit",
    "Analysis.LowerWindow",
    "Analysis.LowerScale",
    "Analysis.LowerReserve",
    "Analysis.LowerCases",
    "Analysis.LowerRoot",
    "Analysis.LowerGrowth",
    "Analysis.LowerFill",
    "Analysis.LowerJoined",
    "Analysis.LowerBalance",
    "Analysis.LowerQuantile",
    "Analysis.LowerRadius",
    "Analysis.LowerRadialMap",
    "Analysis.LowerCutoff",
    "Analysis.LowerRealize",
    "Analysis.LowerGap",
    "Analysis.LowerSqueeze",
    "Analysis.LowerExact",
)
ROOTS = ("Analysis.RealExtremum", "Analysis.B4Optimal", "Analysis.B6Limits", "Analysis.BinaryExact",
         "Analysis.AverageSupport", "Analysis.EndpointIntegral", "Analysis.EndpointAttainment",
         "Analysis.A6Sharp", "Analysis.A7Strict", "Analysis.A5Integer",
         "Analysis.EndpointLaplace", "Analysis.UpperLaw",
         "Analysis.LowerExact")
REGRESSIONS = ("RealRegression.lean", "HiddenRegression.lean", "ZetaRegression.lean", "B4Regression.lean", "B5Regression.lean", "B6Regression.lean",
               "EndpointRegression.lean", "FiniteRegression.lean", "A5Regression.lean", "LaplaceRegression.lean", "UpperRegression.lean", "LowerRegression.lean")
STD_IMPORT = Path("ConstrainedZeta/Vol03/MomentGapAndIdentifiability.olean")
BUILD_LIB = Path(".lake/build/lib/lean")
INSTALL_HINT = (
    "Prepare the pinned cache with 'lake update' in analysis-deps "
    "(with Lean 4.33.1 installed), or set ZETA_MATHLIB to an existing pinned checkout "
    "with its build cache."
)


def command_output(cmd: list[str], *, cwd: Path, env: Mapping[str, str] | None = None) -> str:
    try:
        proc = subprocess.run(cmd, cwd=cwd, env=env, encoding="utf-8", errors="replace",
                              capture_output=True)
    except OSError as exc:
        raise SystemExit(f"[analysis] Cannot run {cmd[0]}: {exc}") from exc
    if proc.returncode:
        raise SystemExit(f"[analysis] {' '.join(cmd)} failed (exit {proc.returncode}): "
                         f"{proc.stderr.strip() or proc.stdout.strip()}")
    return proc.stdout.strip()


def mathlib_libraries() -> list[Path]:
    configured = os.environ.get("ZETA_MATHLIB")
    mathlib = Path(configured).expanduser() if configured else ANALYSIS_DEPS / ".lake/packages/mathlib"
    mathlib = mathlib.resolve()
    if not mathlib.is_dir():
        raise SystemExit(f"[analysis] Mathlib checkout not found at {mathlib}. {INSTALL_HINT}")
    revision = command_output(["git", "--no-optional-locks", "rev-parse", "--verify", "HEAD"],
                              cwd=mathlib)
    if revision != MATHLIB_REV:
        raise SystemExit(f"[analysis] Mathlib HEAD is {revision}; expected {MATHLIB_REV} at {mathlib}")
    if (mathlib / "lean-toolchain").read_text(encoding="utf-8").strip() != LEAN_TOOLCHAIN:
        raise SystemExit(f"[analysis] Mathlib must use {LEAN_TOOLCHAIN}: {mathlib}")
    manifest = json.loads((mathlib / "lake-manifest.json").read_text(encoding="utf-8"))
    package_dirs = (mathlib / manifest["packagesDir"], mathlib.parent)
    libraries = [mathlib / BUILD_LIB]
    for package in manifest["packages"]:
        candidates = [directory / package["name"] / BUILD_LIB for directory in package_dirs]
        library = next((path for path in candidates if path.is_dir()), None)
        # The targeted Mathlib cache need not build packages outside the import closure.
        if library is not None:
            libraries.append(library)
    if not libraries[0].is_dir():
        raise SystemExit(f"[analysis] Mathlib has no build cache at {libraries[0]}. {INSTALL_HINT}")
    print(f"[analysis] Mathlib {revision} at {mathlib}.", flush=True)
    return libraries


def select_toolchain(env: dict[str, str], work: Path) -> None:
    env["ELAN_TOOLCHAIN"] = LEAN_TOOLCHAIN
    version = command_output(["lean", "--version"], cwd=work, env=env)
    if not LEAN_VERSION.search(version):
        raise SystemExit(f"[analysis] Expected Lean 4.33.1, got {version!r}")
    prefix = Path(command_output(["lean", "--print-prefix"], cwd=work, env=env))
    bin_dir = prefix / "bin"
    if any(shutil.which(tool, path=str(bin_dir)) is None for tool in ("lean", "leanchecker")):
        raise SystemExit(f"[analysis] Lean and leanchecker must both be available in {bin_dir}")
    env["PATH"] = os.pathsep.join((str(bin_dir), env.get("PATH", "")))
    print(f"[analysis] {version} ({bin_dir}).", flush=True)


def verify(*, project_lib: Path | None = None, work_root: Path | None = None) -> int:
    """Compile, audit and replay the analysis modules and run all regressions."""
    if __package__:
        from . import verify_all
    else:
        import verify_all

    sources = {module: ROOT.joinpath(*module.split(".")).with_suffix(".lean") for module in MODULES}
    expected_sources = set(sources.values())
    actual_sources = set((ROOT / "Analysis").rglob("*.lean"))
    if actual_sources != expected_sources:
        missing = sorted(str(path.relative_to(ROOT)) for path in expected_sources - actual_sources)
        extra = sorted(str(path.relative_to(ROOT)) for path in actual_sources - expected_sources)
        raise SystemExit(f"[analysis] Source inventory mismatch (missing {missing}, extra {extra})")
    regressions = [ROOT / "scripts" / name for name in REGRESSIONS]
    verify_all.check_sources([*sources.values(), *regressions])
    project_lib = (project_lib or ROOT / BUILD_LIB).resolve()
    if not (project_lib / STD_IMPORT).is_file():
        raise SystemExit(f"[analysis] Missing {STD_IMPORT} under {project_lib}; build the std targets first")
    libraries = mathlib_libraries()
    work_root = (work_root or ROOT / ".lake").resolve()
    with TemporaryDirectory(prefix="verify-analysis-", dir=work_root) as directory:
        work = Path(directory)
        output = work / "lib"
        (output / "Analysis").mkdir(parents=True)
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [output, project_lib, *libraries]))
        for key in ("TEMP", "TMP", "TMPDIR"):
            env[key] = str(work)
        select_toolchain(env, work)
        for source in sources.values():
            artifact = output / source.relative_to(ROOT).with_suffix(".olean")
            verify_all.run_capture(["lean", f"--root={ROOT}", "-o", str(artifact), str(source)],
                                   cwd=work, env=env)
        count = verify_all.audit_axioms(ROOTS, MODULES, lean_command=["lean"], cwd=work,
                                        env=env, project_prefixes=("Analysis",))
        replay = verify_all.run_capture(["leanchecker", "--verbose", "Analysis"], cwd=work, env=env)
        verify_all.check_replay(replay, MODULES)
        for regression in regressions:
            verify_all.run_capture(["lean", f"--root={ROOT}", str(regression)], cwd=work, env=env)
    print(f"[analysis] {len(MODULES)} modules built, axiom-audited and kernel-verified.", flush=True)
    return count


if __name__ == "__main__":
    verify()

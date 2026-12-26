"""Verify source policy, kernel axiom dependencies, and Lean 4.33.1 kernel replay."""

from collections.abc import Collection, Mapping, Sequence
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PROJECT_ROOTS = ("ConstrainedZeta", "ConstrainedZetaBench")
FORBIDDEN = re.compile(
    r"(?<![\w'])(sorry|sorryAx|admit|unsafe|implemented_by|extern|native_decide|axiom)(?![\w'])"
)
SOURCE_TOKENS = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"', re.DOTALL)
COMMENT_DELIMITERS = re.compile(r"/-|-/")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments(text: str) -> str:
    parts = []
    start = 0
    while match := SOURCE_TOKENS.search(text, start):
        parts.append(text[start:match.start()])
        start = match.end()
        token = match.group()
        if token.startswith('"'):
            parts.append(token)
        elif token == "/-":
            depth = 1
            while depth:
                delimiter = COMMENT_DELIMITERS.search(text, start)
                if delimiter is None:
                    raise SystemExit("Unterminated Lean block comment")
                depth += 1 if delimiter.group() == "/-" else -1
                start = delimiter.end()
            parts.append(" ")
        else:
            parts.append(" ")
    parts.append(text[start:])
    return "".join(parts)


def project_sources() -> list[Path]:
    return sorted((ROOT / "ConstrainedZeta").rglob("*.lean")) + [
        ROOT / f"{module}.lean" for module in PROJECT_ROOTS
    ]


def check_source(path: Path) -> None:
    if match := FORBIDDEN.search(strip_comments(path.read_text(encoding="utf-8-sig"))):
        raise SystemExit(f"Forbidden token '{match.group()}' in {path}")


def check_sources(paths: Sequence[Path] | None = None) -> int:
    if paths is None:
        paths = project_sources()
    if not paths:
        raise SystemExit("Source policy requires a nonempty Lean source inventory")
    for path in paths:
        check_source(path)
    print(f"[policy] Checked {len(paths)} Lean files: 0 forbidden tokens.")
    return len(paths)


def _count_audit_report(
    output: str,
    expected_modules: Collection[str],
    project_prefixes: Collection[str],
) -> int:
    expected = set(expected_modules)
    try:
        report = json.loads(output)
        imported_modules = report["importedModules"]
        modules = report["modules"]
        if not isinstance(imported_modules, list) or not all(
            isinstance(name, str) and name for name in imported_modules
        ):
            raise ValueError("invalid import closure")
        imported = set(imported_modules)
        if len(imported) != len(imported_modules) or not expected <= imported:
            raise ValueError("import closure does not cover every expected module exactly once")
        unexpected = {
            module for module in imported - expected
            if any(module == prefix or module.startswith(prefix + ".") for prefix in project_prefixes)
        }
        if unexpected:
            raise ValueError(f"unexpected compiled project modules: {sorted(unexpected)}")

        if not isinstance(modules, list):
            raise ValueError("invalid module inventory")
        audited_modules = set()
        total = 0
        for module in modules:
            name = module["name"]
            if not isinstance(name, str) or name not in expected or name in audited_modules:
                raise ValueError(f"unexpected or repeated module {name!r}")
            audited_modules.add(name)
            count = module["count"]
            declarations = module["declarations"]
            if type(count) is not int or not isinstance(declarations, list) or count != len(declarations):
                raise ValueError(f"incomplete declaration inventory for {name}")
            names = set()
            for declaration in declarations:
                decl = declaration["name"]
                kind = declaration["kind"]
                axioms = declaration["axioms"]
                if not isinstance(decl, str) or not decl or decl in names:
                    raise ValueError(f"invalid or repeated declaration in {name}: {decl!r}")
                names.add(decl)
                if kind not in ("theorem", "axiom", "opaque") or not isinstance(axioms, list) or not all(
                    isinstance(axiom, str) and axiom for axiom in axioms
                ):
                    raise ValueError(f"invalid axiom record for {name}.{decl}")
                disallowed = set(axioms) - ALLOWED_AXIOMS
                if kind == "axiom" or disallowed:
                    raise ValueError(f"disallowed axioms {sorted(disallowed)} in {name}: {kind} {decl}")
            total += count
        if audited_modules != expected:
            raise ValueError(f"missing modules: {sorted(expected - audited_modules)}")
        if total == 0:
            raise ValueError("zero audited declarations")
        return total
    except (KeyError, TypeError, ValueError) as exc:
        raise SystemExit(f"[audit] Invalid audit report: {exc}") from exc


def audit_axioms(
    roots: Sequence[str],
    expected_modules: Collection[str],
    *,
    lean_command: Sequence[str] = ("lake", "env", "lean"),
    cwd: Path = ROOT,
    env: Mapping[str, str] | None = None,
    project_prefixes: Collection[str] = (),
) -> int:
    """Import the compiled roots and audit the complete private data of each expected module."""
    expected = set(expected_modules)
    if not roots or len(set(roots)) != len(roots) or not expected or not set(roots) <= expected:
        raise SystemExit("[audit] Nonempty roots and expected modules are required, with every root included")
    helper = ROOT / "scripts" / "AuditAxioms.lean"
    cmd = [*lean_command, "--run", str(helper), *roots, "--", *sorted(expected)]
    print(f"[run] {' '.join(cmd[:len(lean_command) + 2])} {' '.join(roots)} -- ({len(expected)} modules)")
    proc = subprocess.run(cmd, cwd=cwd, env=env, encoding="utf-8", errors="replace", capture_output=True)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    if proc.returncode:
        if proc.stdout and not proc.stdout.lstrip().startswith("{"):
            sys.stderr.write(proc.stdout)
        raise SystemExit(f"[audit] Lean audit failed (exit {proc.returncode})")
    total = _count_audit_report(proc.stdout, expected, project_prefixes)
    print(f"[audit] {len(expected)} modules, {total} declarations within {sorted(ALLOWED_AXIOMS)}.")
    return total


def run_capture(
    cmd: list[str], *, cwd: Path = ROOT, env: Mapping[str, str] | None = None
) -> str:
    print(f"[run] {' '.join(cmd)}")
    proc = subprocess.run(cmd, cwd=cwd, env=env, encoding="utf-8", errors="replace", capture_output=True)
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        raise SystemExit(proc.returncode)
    return (proc.stdout or "") + "\n" + (proc.stderr or "")


def check_replay(output: str, expected: Collection[str]) -> None:
    """Reconcile the module list emitted by the pinned leanchecker --verbose."""
    names = [line.removeprefix("replaying ").strip()
             for line in output.splitlines() if line.startswith("replaying ")]
    want = set(expected)
    if not want or set(names) != want or len(names) != len(want):
        missing = sorted(want - set(names))
        extra = sorted(set(names) - want)
        raise SystemExit(f"Replay inventory mismatch (missing {missing}, extra {extra}, "
                         f"{len(names)} records for {len(want)} modules)")
    print(f"[replay] Covered {len(want)} modules exactly once.")


def main() -> None:
    import check_real

    paths = project_sources()
    check_sources(paths)
    expected_modules = {".".join(path.relative_to(ROOT).with_suffix("").parts) for path in paths}
    check_source(ROOT / "scripts/Regression.lean")
    run_capture([sys.executable, "-B", "scripts/check_rank.py"])
    run_capture([sys.executable, "-B", "scripts/generate_rank.py", "--check"])
    run_capture(["lake", "build"])
    run_capture(["lake", "env", "lean", "scripts/Regression.lean"])
    audit_axioms(PROJECT_ROOTS, expected_modules, project_prefixes=PROJECT_ROOTS)
    for root in PROJECT_ROOTS:
        replay = run_capture(["lake", "env", "leanchecker", "--verbose", root])
        check_replay(replay, {m for m in expected_modules if m == root or m.startswith(root + ".")})
    run_capture([sys.executable, "-B", "scripts/test_audit_axioms.py",
                 "--lean", "lean", "--scratch", str(ROOT / ".lake")])
    check_real.verify()
    print("[ok] Std, benchmark and analysis targets built, axiom-audited and replayed.")


if __name__ == "__main__":
    main()

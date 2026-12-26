"""Record input hashes and successful commands around the standard verifier."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd().resolve()
target = root / "scripts/verify_all.py"
mathlib = (root / "analysis-deps/.lake/packages/mathlib").resolve()
dest = Path(os.environ["RUNNER_TEMP"]) / "evidence"
dest.mkdir(exist_ok=True)
assert __debug__ and root == Path(os.environ["GITHUB_WORKSPACE"]).resolve()
assert os.environ["GITHUB_EVENT_NAME"] == "workflow_dispatch"


def now():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def inventory():
    files = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")
    paths = [k for k in files if k and not k.startswith(".github/")]
    assert len(paths) == 233 and sum(k.endswith(".lean") for k in paths) == 223
    data = {k: sha(root / k) for k in sorted(paths)}
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    assert hashlib.sha256(raw).hexdigest() == os.environ["INPUT_SHA256"]
    return data


def save():
    tmp = dest / "progress.tmp"
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp.replace(dest / "progress.json")


def record(frame, event, value):
    if event != "return" or value is None:
        return
    name = frame.f_code.co_name
    if name not in {"run_capture", "audit_axioms"} or Path(frame.f_code.co_filename).resolve() != target:
        return
    local = frame.f_locals
    assert local["proc"].returncode == 0
    row = {"utc": now(), "returncode": 0}
    if name == "run_capture":
        cmd = local["cmd"]
        row["command"] = cmd
        if cmd[0] == "lean" and "-o" in cmd:
            source = Path(cmd[-1])
            key = source.relative_to(root).as_posix()
            artifact = Path(cmd[cmd.index("-o") + 1])
            assert key.startswith("Analysis/") and key not in state["analysis"]
            assert artifact.is_relative_to(root / ".lake") and artifact.suffix == ".olean"
            assert artifact.stat().st_size > 0 and sha(source) == inputs[key]
            state["analysis"][key] = {
                "source": inputs[key], "target": sha(artifact), "bytes": artifact.stat().st_size
            }
    else:
        row.update(audit=value, modules=len(local["expected"]))
    state["batches"].append(row)
    save()


inputs = inventory()
commit = command("git", "rev-parse", "HEAD")
assert commit == os.environ["GITHUB_SHA"]
envinfo = {
    "version": command("lean", "--version"),
    "lake": command("lake", "--version"),
    "commit": command("git", "-C", str(mathlib), "rev-parse", "HEAD"),
}
assert "4.33.1" in envinfo["version"]
assert envinfo["commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
state = {
    "start": now(), "status": "started", "repository": os.environ["GITHUB_REPOSITORY"],
    "run_id": os.environ["GITHUB_RUN_ID"], "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "event": os.environ["GITHUB_EVENT_NAME"], "commit": commit,
    "root": str(root), "mathlib": str(mathlib), "envinfo": envinfo,
    "input_digest": os.environ["INPUT_SHA256"], "runner_sha256": sha(Path(__file__)),
    "workflow_sha256": sha(root / ".github/workflows/verify.yml"),
    "batches": [], "analysis": {},
}
save()
sys.path.insert(0, str(target.parent))
sys.argv = [str(target)]
sys.setprofile(record)
try:
    runpy.run_path(str(target), run_name="__main__")
finally:
    sys.setprofile(None)

assert [(q["modules"], q["audit"]) for q in state["batches"] if "audit" in q] == [(53, 2116), (156, 2083)]
assert set(state["analysis"]) == {k for k in inputs if k.startswith("Analysis/") and k.endswith(".lean")}
assert len(state["analysis"]) == 156 and inventory() == inputs
state.update(end=now(), status="verifier returned successfully")
save()

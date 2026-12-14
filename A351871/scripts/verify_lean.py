"""Run the standalone Lean proofs and the official checker on macOS/Linux."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ENTRY = ROOT / "entries/a351871/original"
SOURCE = ENTRY / "oeis-a351871.R1.H2.R1.lean"
SOURCE_SHA = "94dacfe13d8bf9c45abb6d1b63c657bea57c9f234697a0836b5432f128fc4c2f"
OMA_SHA = "d57003722e57f0690e4d3c7b8617b71f323bbe94"
FC_SHA = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_SHA = "0df444a360eaa60ab8c11dca51a86af692955474"
OMA_FILES = [
    "tools/check.sh", "tools/lint.py", "tools/oma_guard.lean", "tools/oma_stage.lean",
    "tools/oma_audit.lean", "data/catalog.json", "data/extra.json", "data/extra2.json",
    "data/extra3.json.gz", "data/placeholders.json", "statements/oeis-a351871.lean",
    "reductions/oeis-a351871.R1.lean",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd, *, capture=False, env=None):
    proc = subprocess.run(args, cwd=cwd, text=True, env=env,
                          stdout=subprocess.PIPE if capture else None)
    if proc.returncode and capture:
        print(proc.stdout, file=sys.stderr)
    proc.check_returncode()
    return proc.stdout


def checkout(path, url, commit, files=()):
    if not path.exists():
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            clone = Path(temp) / "checkout"
            clone.mkdir()
            run(["git", "init", "-q"], clone)
            run(["git", "remote", "add", "origin", url], clone)
            flags = []
            if files:
                run(["git", "sparse-checkout", "init", "--no-cone"], clone)
                run(["git", "sparse-checkout", "set", "--no-cone", *["/" + f for f in files]], clone)
                flags = ["--filter=blob:none"]
            run(["git", "fetch", "-q", "--depth=1", *flags, "origin", commit], clone)
            run(["git", "checkout", "-q", "--detach", "FETCH_HEAD"], clone)
            clone.rename(path)
    if run(["git", "rev-parse", "HEAD"], path, capture=True).strip() != commit:
        raise ValueError(f"Unexpected revision in {path}. Choose a fresh --work-dir.")


def local_checks(out, entries):
    version = run(["lean", "--version"], LEAN, capture=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(f"Expected Lean 4.33.1, found {version}")
    run(["lake", "exe", "cache", "get", "Mathlib"], LEAN)
    actual = run(["git", "rev-parse", "HEAD"], LEAN / ".lake/packages/mathlib", capture=True)
    if actual.strip() != MATHLIB_SHA:
        raise ValueError("Mathlib revision differs from the release lock.")
    run(["lake", "build"], LEAN)
    for entry in entries:
        log = run(["lake", "env", "lean", "-DwarningAsError=true", entry["audit_file"]],
                  LEAN, capture=True)
        reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log))
        reports.update((n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", log))
        if set(reports) != set(entry["audited_declarations"]):
            raise ValueError(f"Incomplete axiom audit:\n{log}")
        for name, summary in reports.items():
            if {s.strip() for s in summary.split(",") if s.strip()} - ALLOWED:
                raise ValueError(f"Unexpected axiom for {name}: {summary}")
        (out / (entry["id"] + "-standalone-lean.txt")).write_text(version + "\n" + log)
        print(log, end="", flush=True)


def original_check(work, out):
    oma = work / "open-math-agents"
    fc = work / "formal-conjectures"
    checkout(oma, "https://github.com/lefttosolve2/open-math-agents.git", OMA_SHA, OMA_FILES)
    checkout(fc, "https://github.com/google-deepmind/formal-conjectures.git", FC_SHA)
    run(["git", "diff", "--quiet", "HEAD", "--", *OMA_FILES], oma)
    run(["git", "diff", "--quiet", "HEAD", "--", "lean-toolchain", "lake-manifest.json"], fc)
    # Reuse the version-matched Mathlib cache in both projects.
    pkgdir = fc / ".lake/packages"
    pkgdir.mkdir(parents=True, exist_ok=True)
    for pkg in json.loads((fc / "lake-manifest.json").read_text())["packages"]:
        dest = pkgdir / pkg["name"]
        source = LEAN / ".lake/packages" / pkg["name"]
        if not dest.exists() and not dest.is_symlink():
            dest.symlink_to(source.resolve(), target_is_directory=True)
        if run(["git", "rev-parse", "HEAD"], dest, capture=True).strip() != pkg["rev"]:
            raise ValueError(f"Dependency revision mismatch: {pkg['name']}")
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError("The registered original source has changed.")
    rel = Path("reductions") / SOURCE.name
    (oma / rel).write_bytes(raw)
    verdict = out / "official-verdict.json"
    run(["bash", "tools/check.sh", str(rel), str(verdict)], oma, env=dict(os.environ, OMA_FC=str(fc)))
    result = json.loads(verdict.read_text())
    if (result.get("verdict"), result.get("type"), result.get("target")) != (
        "accepted", "reduction", "OMA.R_oeis_a351871_R1.H2"
    ):
        raise ValueError(f"Unexpected platform verdict. See {verdict}")
    # The pinned compiler needs both the standalone and the platform modules.
    prefix = run(["lean", "--print-prefix"], LEAN, capture=True).strip()
    lake_paths = run(["lake", "env", "printenv", "LEAN_PATH"], LEAN, capture=True).strip()
    paths = [str(fc / ".lake/build/lib/lean")] + [
        str((LEAN / value).resolve()) for value in lake_paths.split(os.pathsep) if value
    ]
    log = run([str(Path(prefix) / "bin/lean"), "-DwarningAsError=true", str(ENTRY / "BridgeAudit.lean")],
              LEAN, capture=True, env=dict(os.environ, LEAN_PATH=os.pathsep.join(paths)))
    if "does not depend on any axioms" not in log:
        raise ValueError(f"Unexpected bridge audit:\n{log}")
    (out / "bridge-lean.txt").write_text(log)
    print("Official checker accepted the original reduction.", flush=True)
    print(log, end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-only", action="store_true", help="check the standalone Lean modules only")
    parser.add_argument("--work-dir", type=Path, default=ROOT / ".aifm-work", help="private verification cache")
    args = parser.parse_args()
    needed = ["git", "lean", "lake"] + ([] if args.local_only else ["bash", "timeout"])
    missing = [cmd for cmd in needed if not shutil.which(cmd)]
    if missing:
        parser.error("Missing " + ", ".join(missing) + ". See README.md for setup.")
    entries = json.loads((ROOT / "ai_for_math/catalog.json").read_text())
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    with (work / "verify.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        # An independent directory per attempt keeps a failed run distinguishable.
        out = Path(tempfile.mkdtemp(prefix="results-", dir=work))
        print(f"Results directory: {out}", flush=True)
        local_checks(out, entries)
        if not args.local_only:
            original_check(work, out)
        (out / "completed.txt").write_text("standalone\n" if args.local_only else "standalone, original, bridge\n")
    print(f"Verification completed: {out}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))

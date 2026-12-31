"""Check the published snapshot. See README.md for the Lean and Mathlib setup."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "grid432"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def preflight():
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8")
    checked = set()
    for line in manifest.splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        require(path.is_relative_to(ROOT) and path.is_file() and name not in checked,
                f"Missing or invalid path: {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                f"File differs from the published snapshot: {name}")
        checked.add(name)
    sources = {p.relative_to(ROOT).as_posix() for p in (PROJECT / "src").rglob("*.lean")}
    require(len(sources) == 127 and sources.issubset(checked), "Expected 127 proof modules")
    print(f"SNAPSHOT PASS  {len(checked)} files", flush=True)
    subprocess.run([sys.executable, "-I", "-X", "utf8", "verify.py", "--sources-only"],
                   cwd=PROJECT, check=True)
    subprocess.run([sys.executable, "-I", "-X", "utf8", "review/check_thin.py"],
                   cwd=ROOT, check=True)


def check_lean(args):
    lean = shutil.which("lean")
    require(lean and os.environ.get("LEAN_PATH"), "Run lake env python ../check.py from grid432/")
    command = [sys.executable, "-I", "-X", "utf8", "-u", "verify.py", "--threads", str(args.threads)]
    if args.objects:
        command.extend(["--objects", str(args.objects.resolve())])
    with subprocess.Popen(command, cwd=PROJECT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace") as proc:
        logs = None
        for line in proc.stdout:
            print(line, end="", flush=True)
            if line.startswith("Logs: "):
                logs = Path(line[6:].strip()).resolve()
        require(proc.wait() == 0, "Primary verification failed")
    require(logs and logs.is_relative_to(PROJECT / ".lake"), "Cannot locate the run directory")
    objects = args.objects.resolve() if args.objects else logs / "objects"
    env = os.environ.copy()
    env["LEAN_PATH"] = str(objects) + os.pathsep + env["LEAN_PATH"]
    for name, count in (("fresh/IndependentCheck.lean", 11), ("review/ThinWitness.lean", 1)):
        log = logs / (Path(name).stem + ".log")
        with log.open("wb") as f:
            result = subprocess.run(
                [lean, "-s65536", f"-j{args.threads}", "-DwarningAsError=true", name],
                cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT)
        output = log.read_text(encoding="utf-8-sig")
        print(output, flush=True)
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
        require(result.returncode == 0 and len(reports) == count
                and all(set(map(str.strip, row.split(","))) ==
                        {"propext", "Classical.choice", "Quot.sound"} for row in reports),
                f"Supplementary check failed. See {log}")
    print("PASS  127 modules, kernel replay, both supplementary Lean checks", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true", help="check files and combinatorial witness only")
    mode.add_argument("--objects", type=Path, help="optional local object directory, hash-checked before use")
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    require(args.threads > 0, "Use at least one thread")
    preflight()
    if not args.offline:
        check_lean(args)


if __name__ == "__main__":
    main()

"""Rebuild all local proof sources, check their public types, then replay them.

Run with 'lake env python verify.py' after installing the pinned Mathlib cache.
The optional --objects path is only for the original, locally compiled cache.
It checks the archived SHA-256 of every object before asking Lean to load it.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
PIN = "4.32.2"
FULL = "GridGenus.Top.MillichapSalinas.conjecture_one"
AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
CHECKS = {"Schoenflies.jordan_schoenflies_of_homeomorph"} | {
    "GridGenus.Top." + x for x in (
        "DiskStar.planeSchoenflies", "insertLinear", "insertRadial",
        "relativeTriangulation", "insertOne", "polygonClassification",
        "fullYoungs", "youngsVerified", "classicalYoungs",
        "finiteGraphTriangulation", "classicalYoungsCuts", "lowerFiniteGraph",
        "youngsEmbedding"
    )
}
CHECKS.update([
    "GridGenus.Top.Suppression.branch",
    "GridGenus.Top.Suppression.chain",
    "GridGenus.Top.Suppression.Chain.faces",
    "GridGenus.Top.Suppression.Chain.counts",
    "GridGenus.Top.Suppression.suppress_counts",
    "GridGenus.Top.Suppression.suppress_deficit",
    "GridGenus.Top.Suppression.restriction_le",
    "GridGenus.Top.Suppression.recover",
    "GridGenus.Top.Suppression.recover_embedding",
    "GridGenus.Top.grid_lower",
    "GridGenus.Top.grid_attained",
    "GridGenus.Top.grid_least",
    "GridGenus.Top.grid_minimum_cellular",
    "GridGenus.Top.grid_end_to_end",
    "GridGenus.Top.MillichapSalinas.evaluate",
    "GridGenus.Top.MillichapSalinas.least",
    "GridGenus.Top.MillichapSalinas.one_even",
    "GridGenus.Top.MillichapSalinas.two_even",
    "GridGenus.Top.MillichapSalinas.three_even",
    "GridGenus.Top.MillichapSalinas.conjecture_one",
    "GridGenus.Top.MillichapSalinas.axes",
    "GridGenus.Top.MillichapSalinas.all_orders"
])

DIRECT = set([
    "GridGenus.Top.MillichapSalinas.continuous_embedding",
    "GridGenus.Top.MillichapSalinas.sharp",
    "GridGenus.Top.MillichapSalinas.optimal"
])

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read(p):
    return p.read_text(encoding="utf-8-sig")

def require(test, message):
    if not test:
        raise SystemExit(message)

def checked_sources():
    modules = json.loads(read(ROOT / "modules.json"))
    wanted = {v["file"] for v in modules.values()}
    actual = {p.relative_to(SRC).as_posix() for p in SRC.rglob("*.lean")}
    require(actual == wanted, "File inventory mismatch: " + repr(actual ^ wanted))
    seen = set()
    for n, meta in modules.items():
        rel = meta["file"]
        require(n.replace(".", "/") + ".lean" == rel, "Bad module path: " + n)
        path = SRC / rel
        require(sha(path) == meta["sha256"], "Source changed: " + rel)
        deps = re.findall(r"(?m)^(?:public )?import[ \t]+([\w.]+)[ \t]*(?:--.*)?$", read(path))
        require(deps == meta["imports"], "Imports differ in " + rel)
        for d in deps:
            require(d in seen or d == "Std" or d.startswith("Mathlib."),
                    "Unknown or out-of-order import in " + n + ": " + d)
        seen.add(n)
    require({"FullYoungs","GridConjecture","MinimumEmbedding"} <= set(modules), "Missing endpoint")
    print("SOURCE PASS", len(seen), "modules", flush=True)
    return modules

def check_axioms(log, expected=CHECKS | DIRECT):
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    require(expected == {n for n, _ in rows}, "Missing or unexpected axiom report")
    for n, line in rows:
        got = {s.strip() for s in line.split(",")}
        require(got == AXIOMS, "Unexpected axioms for " + n + ": " + line)
    print("AXIOM PASS", len(rows), "declarations", flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--objects", type=Path, help="Check pinned local objects and replay")
    mode.add_argument("--sources-only", action="store_true", help="Integrity check only, no Lean")
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    modules = checked_sources()
    if args.sources_only:
        return
    lean = shutil.which("lean")
    require(lean, "Please put Lean 4.32.2 on PATH")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    require("version " + PIN + "," in version, "Unexpected Lean: " + version)
    print(version, flush=True)
    incoming = [str(Path(d).resolve()) for d in os.getenv("LEAN_PATH", "").split(os.pathsep) if d]
    require(incoming, "No LEAN_PATH. Use lake env python verify.py")
    work = ROOT / ".lake"
    work.mkdir(exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="grid-check-", dir=work))
    objects = args.objects.resolve() if args.objects else run / "objects"
    cache = json.loads(read(ROOT / "records/objects.json")) if args.objects else None
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(objects), *incoming])
    print("Logs:", run, flush=True)
    start = time.monotonic()

    def call(label, cwd, flags):
        log = run / (label + ".log")
        with log.open("wb") as f:
            proc = subprocess.run([lean, "-s65536", "-j" + str(args.threads), *flags],
                                  cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
        text = read(log)
        if proc.returncode or re.search(r"\bsorryAx\b|PANIC|declaration uses .sorry.|uncaught exception|error:", text):
            print(text[-5500:])
            raise SystemExit("Lean check failed: " + str(log))
        return text

    for i, (name, meta) in enumerate(modules.items(), 1):
        src = meta["file"]
        obj = (objects / src).with_suffix(".olean")
        if cache is not None:
            require(obj.is_file() and sha(obj) == cache[name]["sha256"],
                    "Cached object differs: " + name)
            continue
        obj.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-Dlinter.all=false", "-DmaxHeartbeats=2600000"]
        if name.startswith(("Schoenflies.", "JordanBatch", "PublishedJordan")):
            flags = ["-DmaxSynthPendingDepth=3", "-DrelaxedAutoImplicit=false"]
        elif name in {"FullYoungs","EdgeIntervals","CollapseChains","GridRecovery","GridConjecture","MinimumEmbedding"}:
            flags = []
        print(f"[{i}/{len(modules)}] {name}", flush=True)
        output = call(name, SRC, [*flags, "-o", str(obj), src])
        require(obj.is_file(), "Missing build output: " + name)
        if name == "GridConjecture":
            check_axioms(output, CHECKS)
        if name == "MinimumEmbedding":
            check_axioms(output, DIRECT)
    print("OBJECT HASH PASS" if cache else "SOURCE BUILD PASS", len(modules), flush=True)
    check_axioms(call("Audit", ROOT, ["Audit.lean"]))
    print("Expanded statement checks passed. Starting kernel replay.", flush=True)
    replay = call("Replay", ROOT, ["--run", "Replay.lean"])
    names = set(re.findall(r"(?m)^Replay ([\w.]+) ", replay))
    require(names == set(modules), "Replayed module mismatch: " + repr(names ^ set(modules)))
    require(replay.rstrip().endswith("KERNEL REPLAY PASS  " + FULL), "Missing replay conclusion")
    require(replay.count("DEPENDENCY PASS") == 6, "Missing transitive dependency check")
    print("\n".join(replay.splitlines()[-61:]))
    print(f"PASS in {time.monotonic() - start:.1f}s", flush=True)

if __name__ == "__main__":
    main()


"""Rebuild the finite migration witness from the archived angular data.

Use Lake's environment (see README.zh.md), Python 3.11+ and the pinned
sources. Optional reuse is restricted to one's own trusted local runs.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
CACHE = HERE / ".replay"
ART = CACHE / "art"
PIN = "f5a3838cc80a0fb3a9dc64c1c0b637158605fde638cdde34548a62be3702a6b0"
N = 454


def require(ok, detail):
    if not ok:
        raise RuntimeError(str(detail))


def digest(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sources(p):
    # Tolerate Git's CRLF conversion on Windows.
    return hashlib.sha256(Path(p).read_text("utf8").encode()).hexdigest()


def extract(archive, target, count=N):
    require(digest(archive) == PIN, "archive SHA-256 mismatch")
    names = ["pilot_table.json", "exact.py", "tolean.py"]
    for i in range(count):
        names += [f"calc/c{i:03d}.npz", f"calc/verified{i:03d}.json"]
    with zipfile.ZipFile(archive) as z:
        for name in names:
            dest = target / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            raw = z.read(name)
            if dest.exists():
                require(dest.read_bytes() == raw, "unexpected local file " + name)
            else:
                dest.write_bytes(raw)


def gates(where):
    out = where / "ends"
    out.mkdir(exist_ok=True)
    for i in range(N+1):
        src = where / "packed" / f"p{min(i,N-1):03d}" / ("r.bin" if i == N else "l.bin")
        (out / f"e{i:03d}.bin").write_bytes(src.read_bytes())
    full = (out / "e454.bin").read_bytes()
    require(len(full) % 72 == 0, "invalid terminal row size")
    pad = 1 << 287
    row = [int.from_bytes(full[j:j+36], "little")-pad for j in range(0,len(full),36)]
    target = [(-505344,-2167040), (-284416,-814080), (-38400,-388608),
              (43520,-103168), (43520,70400), (-4352,0)]
    for i, (x,y) in enumerate(target):
        row[2*i] -= x << 236
        row[2*i+1] += y << 236
    (out / "error.bin").write_bytes(b"".join((x+pad).to_bytes(36,"little") for x in row))


def verify_bins(root, manifest, prefix=""):
    for name, sha in manifest.items():
        if name.startswith(prefix):
            f = root / name
            if not f.is_file() or digest(f) != sha:
                return False
    return True


def prepare(archive, manifest):
    if archive:
        extract(archive, CACHE)
        todo = [i for i in reversed(range(N))
                if not verify_bins(CACHE, manifest, f"packed/p{i:03d}/")]
        if todo:
            print("Converting", len(todo), "rows", flush=True)
            # Imported only from the hash-pinned archive.
            sys.path.insert(0, str(CACHE))
            from tolean import input_of
            for i in todo:
                input_of(i)
                require(verify_bins(CACHE, manifest, f"packed/p{i:03d}/"), f"row {i}")
                print("packed", i, flush=True)
        gates(CACHE)
    require(verify_bins(CACHE, manifest),
            "binary inputs missing or changed. Supply --zip /path/to/Migration-Angle-Inputs.zip")
    print("All binary inputs match.", flush=True)

def audit(name, data, count):
    require(not any(bad in data for bad in ("error:", "warning:", "sorryAx")), name)
    raw = re.findall(r"depends on axioms:\s*\[([^]]*)\]", data)
    atoms = [a.strip() for s in raw for a in s.split(",") if a.strip()]
    native = [a for a in atoms if "native_decide.ax_" in a]
    pure = {"propext", "Classical.choice", "Quot.sound"}
    for a in set(atoms).difference(pure):
        require(re.fullmatch(r"(?:MigrationWitness\.)?(?:P[0-9]{3}\.)?"
                             r"(?:actual|localFlow)\._native\.native_decide\.ax_[0-9_]+", a), a)
    require(len(native) == count, (name, len(native), count))
    if count == 2*N:
        expected = {(i,k) for i in range(N) for k in ("actual","localFlow")}
        actual = {(int(i),k) for i,k in re.findall(
            r"P([0-9]{3})\.(actual|localFlow)\._native\.", data)}
        require(actual == expected, "final audit incomplete")
    if name == "Arrival":
        require("MigrationWitness.boundary" in data and set(atoms) == pure, name)


def build(src, count, lean, env, mem):
    name = src.stem
    start = time.monotonic()
    print("checking", name, flush=True)
    obj = ART / (name+".olean")
    cmd = [lean, "-j1", "-M"+str(mem), "-R", str(src.parent),
           "-o", str(obj), str(src)]
    proc = subprocess.run(cmd, cwd=CACHE, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    (ART / (name+".log")).write_bytes(proc.stdout)
    if proc.returncode:
        sys.stdout.buffer.write(proc.stdout[-2400:])
        raise RuntimeError("Lean failed in " + name)
    audit(name, proc.stdout.decode(), count)
    print("passed", name, round(time.monotonic()-start,1), "s", flush=True)


def environment():
    env = os.environ.copy()
    bases = [str(Path(x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep) if x]
    require(bases, "Run with lake env python as described in the README.")
    env["LEAN_PATH"] = os.pathsep.join([str(ART)]+bases)
    return env


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--zip", type=Path, help="verified input archive")
    ap.add_argument("--prepare-only", action="store_true")
    ap.add_argument("--resume", action="store_true",
                    help="reuse trusted objects from this checkout and toolchain")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--memory", type=int, default=6400, help="Lean allocator limit in MiB")
    ap.add_argument("--free-normal", action="store_true",
                    help="also check the free theorem with material parametrization")
    ap.add_argument("--penalized", action="store_true",
                    help="also check the separate positive-penalty theorem")
    opt = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization disables checks in the input converter")
    CACHE.mkdir(exist_ok=True)
    ART.mkdir(exist_ok=True)
    info = json.loads((HERE/"verification.json").read_bytes())
    require({j["name"] for j in info["normal"]} == {"FreeNormalVerified","PenalizedVerified"},
            "missing normal conclusions")
    require(info["archive"] == PIN and len(info["bins"]) == 6*N+N+2, "wrong input manifest")
    prepare(opt.zip, info["bins"])
    if opt.prepare_only:
        return
    env = environment()
    ver = subprocess.check_output([opt.lean,"--version"], cwd=CACHE, env=env).decode().strip()
    print(ver, flush=True)
    require("4.33.1" in ver, "use the pinned Lean version")
    state = {}
    for job in info["modules"]:
        name, count = job["name"], job["computations"]
        src = HERE / (name+".lean")
        require(sources(src) == job["source"], f"source changed: {name}")
        obj = ART / (name+".olean")
        receipt = ART / (name+".json")
        meta = {"version": ver, "source": job["source"],
                "deps": {n: state[n] for n in job["deps"]}}
        reuse = False
        if opt.resume and obj.exists() and receipt.exists():
            reuse = json.loads(receipt.read_bytes()) == dict(meta, obj=digest(obj))
        if reuse:
            audit(name, (ART/(name+".log")).read_text("utf8"), count)
            print("trusted cache", name, flush=True)
        else:
            build(src, count, opt.lean, env, opt.memory)
        state[name] = digest(obj)
        receipt.write_text(json.dumps(dict(meta, obj=state[name])), encoding="utf8")
    require("MigrationVerified" in state, "missing free theorem")
    if opt.free_normal or opt.penalized:
        for job in info["normal"]:
            if (job["name"] == "FreeNormalVerified" and not opt.free_normal or
                    job["name"] == "PenalizedVerified" and not opt.penalized):
                continue
            src = HERE.parents[1]/job["project"]/"Native"/(job["name"]+".lean")
            require(sources(src) == job["source"], f"source changed: {src}")
            build(src, 2*N, opt.lean, env, opt.memory)
    print("Verified. Inspect the final #print axioms output in", ART)


if __name__ == "__main__":
    main()

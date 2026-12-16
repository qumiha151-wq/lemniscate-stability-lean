"""Recheck the terminal time slab using kernel reduction. Run in a Lake environment."""
from pathlib import Path
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import zlib

HERE = Path(__file__).resolve().parent
ART = HERE / ".build"
NATIVE = HERE.parent / "Native"
EXPECTED = {"KSectionFull453": ["accepted", "actual"],
            "KSectionEdge453": ["edge_checks", "localFlow"]}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def prepare():
    inputs = json.loads((HERE / "p453.json").read_bytes())
    manifest = json.loads((NATIVE / "verification.json").read_bytes())["bins"]
    files = {f"packed/p453/{k}.bin" for k in ("l", "r", "q", "b", "p", "mu")}
    require(set(inputs) == files, "wrong input list")
    for name in sorted(files):
        b = zlib.decompress(base64.b64decode(inputs[name], validate=True))
        require(digest(b) == manifest[name], name)
        p = ART / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(b)
    for i, k in [(453, "l"), (454, "r")]:
        name = f"ends/e{i}.bin"
        b = (ART / f"packed/p453/{k}.bin").read_bytes()
        require(digest(b) == manifest[name], name)
        (ART / "ends").mkdir(exist_ok=True)
        (ART / name).write_bytes(b)
    # Compare the trial, boundary and budget expressions to the full verification.
    def between(file, left, right):
        return file.read_text("utf8").split(left, 1)[1].split(right, 1)[0].strip()
    trial = between(NATIVE / "Part446_453.lean", "namespace P453", "theorem actual")
    require(trial == between(HERE / "KSectionFull453.lean", "namespace P453",
                             "open MigrationGeometry.RestartDuhamel.ExactInitial"), "trial")
    data = between(NATIVE / "Check434_453.lean", "namespace P453", "theorem localFlow")
    require(data == between(HERE / "KSectionEdge453.lean", "namespace P453",
                            "theorem edge_checks"), "side conditions")
    for nm in ("E453", "E454"):
        def line(file):
            return next(x for x in file.read_text("utf8").splitlines() if x.startswith("def "+nm+" "))
        require(line(NATIVE / "Gates.lean") == line(HERE / "Gates.lean"), nm)


def main():
    ART.mkdir(exist_ok=True)
    prepare()
    lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    require(paths, "Use lake env python Kernel/recheck.py")
    env["LEAN_PATH"] = os.pathsep.join([str(ART)] + paths)
    version = subprocess.check_output([lean, "--version"], env=env).decode().strip()
    require("4.33.1" in version, version)
    report = {"lean": version, "checked": {}}
    for src in [NATIVE / "Wire.lean", HERE / "Gates.lean",
                HERE / "KSectionFull453.lean", HERE / "KSectionEdge453.lean"]:
        name = src.stem
        print("Checking", name, flush=True)
        now = time.monotonic()
        cmd = [lean, "-j1", "-M4200", "-R", str(src.parent),
               "-o", str(ART / (name+".olean")), str(src)]
        result = subprocess.run(cmd, cwd=ART, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        (ART / (name+".log")).write_bytes(result.stdout)
        log = result.stdout.decode().strip()
        if log:
            sys.stdout.buffer.write(result.stdout)
            sys.stdout.flush()
        require(not result.returncode, (name, result.returncode))
        require(not any(x in log for x in ("error:", "warning:", "sorryAx", "native_decide")), name)
        if name in EXPECTED:
            pat = r"'MigrationWitness\.P453\.(\w+)' depends on axioms:\s*\[([^\]]+)\]"
            pairs = re.findall(pat, log)
            require([k for k, _ in pairs] == EXPECTED[name], (name, log))
            for key, ax in pairs:
                require(set(a.strip() for a in ax.split(",")) <=
                        {"propext", "Classical.choice", "Quot.sound"}, (name, key))
        elapsed = round(time.monotonic()-now, 2)
        report["checked"][name] = {"seconds": elapsed, "axiom_log": log,
          "sha256_lf": digest(src.read_text("utf8").encode())}
        print("Passed", name, elapsed, "s", flush=True)
    (ART / "run.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print("P453 only, covering the terminal slab in physical time.")


if __name__ == "__main__":
    main()

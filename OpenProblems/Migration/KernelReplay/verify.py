"""Replay the closed-curve migration proofs with Lean 4.33.1.

Run under the Lake environment described in README.zh.md. The default
checks both problems. To check just the free reference theorem, give
--problem reference. No network access is needed by this program.
"""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import os
import re
import subprocess
import sys
import time

from generate import (TOTAL, HERE, ORIGINAL, PACKED, STAGE, certificate,
                      prepare_ends, ranges, label, support, put)

LIB = STAGE / "lib"
LOG = STAGE / "logs"
PUBLIC = STAGE / "public-results"
PURE = {"propext", "Classical.choice", "Quot.sound"}
STANDARD = {"migration", "whole"}
FREE = {"Free.free_normal_migration", "Free.free_open"}
PENALTY = {"Penalized.penalized_migration", "Penalized.common_window",
           "Penalized.penalized_open"}


def require(ok, detail):
    if not ok:
        raise RuntimeError(str(detail))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def source(src, name):
    text = src.read_text("utf8")
    put(STAGE / (name + ".lean"), text.encode())
    return text


def check_axioms(s, expected, allowed=PURE):
    require(not any(t in s for t in
                    ["warning:", "error:", "sorryAx", "native_decide", "admit"]),
            "unexpected diagnostic")
    found = {}
    for name, axioms in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]", s):
        a = set(x.strip() for x in axioms.split(",") if x.strip())
        require(a <= allowed, (name, a))
        found[name] = a
    for name in expected:
        require(found.get("Verification."+name) == allowed, (name, "axiom report"))
    return found


def run(cmd, name, env):
    print("Checking", name, flush=True)
    log = LOG / (name + ".log")
    start = time.monotonic()
    with log.open("wb") as f:
        p = subprocess.run(cmd, cwd=STAGE, env=env, stdout=f, stderr=subprocess.STDOUT)
    txt = log.read_text("utf8")
    if p.returncode:
        print(txt[-2400:])
        raise RuntimeError(f"Lean failed on {name}, exit {p.returncode}")
    print(name, round(time.monotonic()-start, 1), "s", flush=True)
    return txt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, help="the hash-pinned angular data archive")
    parser.add_argument("--problem", choices=["all", "reference", "free", "penalized"],
                        default="all")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--resume", action="store_true",
                        help="reuse only trusted local objects with the same libraries")
    parser.add_argument("--ordinary", action="store_true",
                        help="retain full private Lean objects (very high disk demand)")
    parser.add_argument("--generate-only", action="store_true",
                        help="materialise all the Lean inputs without compiling")
    parser.add_argument("--one", type=int, choices=range(TOTAL), metavar="0..453",
                        help="check a single numerical certificate and its support block")
    opt = parser.parse_args()
    require(__debug__, "do not disable Python assertions")
    for p in [LIB, LOG, PUBLIC, STAGE / "trace"]:
        p.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    require(opt.generate_only or paths, "use lake env python")
    env["LEAN_PATH"] = os.pathsep.join([str(LIB), *paths])
    env["LEAN_NAT_MAX_SIZE"] = "2000000000"
    if not opt.generate_only:
        version = subprocess.check_output([opt.lean,"--version"], env=env).decode().strip()
        require("version 4.33.1" in version, version)
        print(version)
    else:
        version = "generation only"

    # Use the earlier program for data conversion and file hashes only.
    cmd = [sys.executable, str(ORIGINAL/"replay.py"), "--prepare-only"]
    if opt.zip:
        cmd += ["--zip", str(opt.zip.resolve())]
    subprocess.run(cmd, check=True)

    record = STAGE / ("ordinary.json" if opt.ordinary else "public.json")
    registry = json.loads(record.read_bytes()) if opt.resume and record.exists() else {}
    pins = json.loads((HERE/"verification.json").read_bytes())["generated"]
    def check(name, expected, is_cert=False):
        src = STAGE / (name+".lean")
        require(digest(src) == pins[name], "generated source mismatch: "+name)
        if opt.generate_only:
            return
        small = is_cert and not opt.ordinary
        obj = (PUBLIC if small else LIB)/(name+".olean")
        log = LOG / (name+".log")
        key = dict(source=digest(src), version=version)
        prior = registry.get(name)
        allowed = {"propext"} if is_cert else PURE
        if (opt.resume and prior and obj.is_file() and log.is_file() and
            prior == dict(key, object=digest(obj), log=digest(log))):
            check_axioms(log.read_text("utf8"), expected, allowed)
            print("Reusing", name)
            return
        args = [opt.lean,"-j1","-s65536"]
        if not small:
            args += ["-o", str(obj)]
        if obj.exists():
            obj.unlink()
        data = run([*args, src.name], name, env)
        check_axioms(data, expected, allowed)
        require(obj.is_file(), "missing object: "+name)
        registry[name] = dict(key, object=digest(obj), log=digest(log))
        put(record, json.dumps(registry, indent=2).encode())

    ids = [opt.one] if opt.one is not None else reversed(range(TOTAL))
    for i in ids:
        check(certificate(i), {f"C{i:03}.certified"}, True)
    for l,r in ranges():
        if opt.one is None or l <= opt.one <= r:
            check(support(l,r), {f"S{i:03}.edge" for i in range(l,r+1)})
    if opt.one is not None:
        print("Single-instance run only")
        return
    prepare_ends()
    source(HERE/"Ends.lean", "Ends")
    check("Ends", {"endpoints"})

    modules = [(HERE/"Chain.lean", "Chain", STANDARD)]
    if opt.problem in ["free","all"]:
        modules.append((HERE/"Free.lean", "Free", FREE))
    if opt.problem in ["penalized","all"]:
        p = HERE.parents[1]/"PenalizedMigration/KernelReplay/Penalized.lean"
        modules.append((p, "Penalized", PENALTY))
    normal = ["Ends"] + [label(l,r) for l,r in ranges()]
    public = [f"Certificate{i:03}" for i in range(TOTAL)]
    bodies = []
    for path, name, theorems in modules:
        text = source(path, name)
        imps = re.findall(r"^import (\S+)$", text, re.M)
        expected = normal + public if name == "Chain" else ["Chain", "PenalizedMigration.BasinAnswer"]
        require(imps == expected, "import list: "+name)
        if opt.ordinary:
            check(name, theorems)
        else:
            require(digest(STAGE/(name+".lean")) == pins[name], name)
            body = re.sub(r"^(?:import [^\n]+\n)+", "", text)
            filename = "Apply" + name + ".lean"
            put(STAGE/filename, body.encode())
            bodies.append(filename)
    if opt.generate_only:
        print("All sources generated. This is not a verification run.")
        return
    if not opt.ordinary:
        # The headers are checked above. Both groups are imported through
        # Lean.importModulesCore, then Lean.finalizeImport at trust level zero.
        source(HERE/"Mix.lean", "Mix")
        require(digest(STAGE/"Mix.lean") == pins["Mix"], "Mix.lean")
        arts = {k: [[str(PUBLIC/(k+".olean"))], []] for k in public}
        setup = dict(name="Joint", isModule=False, importArts=arts, plugins=[],
                     dynlibs=[], package=None, options={})
        if opt.problem != "reference":
            normal.append("PenalizedMigration.BasinAnswer")
        inputs = dict(legacy=normal, modules=public)
        put(STAGE/"Joint.setup.json", json.dumps(setup).encode())
        put(STAGE/"Joint.inputs.json", json.dumps(inputs).encode())
        result = run([opt.lean, "-j1", "-s65536", "--run", "Mix.lean", "Joint", *bodies],
                     "Joint", env)
        require("All inputs checked." in result, "incomplete proof assembly")
        check_axioms(result, set().union(*(m[2] for m in modules)))
        print(result)
    print("Verified", opt.problem, "with", TOTAL, "slabs and standard axioms.")


if __name__ == "__main__":
    main()

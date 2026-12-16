"""Check either open-set theorem after rebuilding the common reference.

Run in the PenalizedMigration Lake environment. Plain Python 3.11+ suffices
for this final step. The separate trajectory build uses its own dependencies.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
OPEN = PROJECT.parent
ART = OPEN / "Migration/Native/.replay/art"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def audit(output, decl):
    key = "'MigrationWitness." + decl + "' depends on axioms:"
    require(output.count(key) == 1, "expected one #print axioms for " + decl)
    left, right = output.split(key)
    require(not left.strip(), "unexpected diagnostics before the axiom report")
    right = right.strip()
    require(right.startswith("[") and right.endswith("]"), "invalid axiom list")
    ax = {s.strip() for s in right[1:-1].split(",")}
    names = ax - STANDARD
    require(STANDARD <= ax and len(names) == 908, "unexpected axiom count")
    checks = set()
    for name in names:
        match = re.fullmatch(
            r"(?:MigrationWitness\.)?P(\d{3})\.(actual|localFlow)\._native\.native_decide\.ax_[0-9_]+",
            name,
        )
        require(match, "unexpected axiom " + name)
        checks.add((int(match.group(1)), match.group(2)))
    expected = {(i, k) for i in range(454) for k in ("actual", "localFlow")}
    require(checks == expected, "missing or duplicated interval check")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--free", action="store_true")
    ap.add_argument("--penalized", action="store_true")
    opt = ap.parse_args()
    require(opt.free or opt.penalized, "choose --free and/or --penalized")
    require((ART / "MigrationVerified.olean").is_file(), "rebuild the free witness with replay.py first")
    dirs = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(ART)] + dirs))
    ver = subprocess.check_output([opt.lean, "--version"], env=env).decode()
    require("4.33.1" in ver, "use the pinned Lean 4.33.1")
    for run, project, module, decl in [
        (opt.free, "Migration", "FreeOpenVerified", "free_open"),
        (opt.penalized, "PenalizedMigration", "PenalizedOpenVerified", "penalized_open"),
    ]:
        if not run:
            continue
        source = OPEN / project / "Native" / (module + ".lean")
        obj = ART / (module + ".olean")
        log = ART / (module + ".log")
        print("Checking", source.name, flush=True)
        cmd = [opt.lean, "-j1", "-M5600", "-R", str(source.parent), "-o", str(obj), str(source)]
        p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log.write_bytes(p.stdout)
        require(p.returncode == 0, "Lean failed, inspect " + str(log))
        audit(p.stdout.decode("utf8"), decl)
        print("Verified MigrationWitness." + decl + " with the same 908 native decisions.", flush=True)


if __name__ == "__main__":
    main()

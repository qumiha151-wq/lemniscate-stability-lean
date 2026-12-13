"""Check that the three embedded Lean tables reproduce the archived data.

The calculation uses exact rational arithmetic and Python 3's standard
library. It establishes provenance and scalar comparisons, without deciding
any geometric hypothesis. Run this file without -O from any directory.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent


def replay(elementary, lean):
    if not __debug__:
        raise RuntimeError("Run Python without -O.")
    for name in ("table", "rate", "load"):
        script = run_path(str(here / ("label_" + name + ".py")))
        raw = script["generate"](elementary)
        path = lean / ("Label" + name.capitalize() + ".lean")
        assert raw == path.read_bytes(), path
        print(path.name, sha256(raw).hexdigest())
    loads = script["loads"](elementary)
    _, geo, caps, _, roots, mesh, _ = run_path(str(elementary / "check_tube.py"))["load"]()
    assert len(loads) == len(geo["rows"]) == len(caps["rows"]) == 454
    total = accumulated = worst = 0
    guard = Q(1000001, 1000000)
    for j in range(454):
        i = 453 - j
        block = i // 2
        k = 24 if j < 320 else 29 if j < 336 else 31 if j < 352 else 32
        q = (12 if j < 320 else 300 if j < 336 else 700 if j < 368
             else 250 if j < 384 else 150 if j < 400 else 40)
        row = roots["rows"][block]
        r = Q(row["root_num"], row["root_den"])
        h = Q(mesh["knots"][block+1] - mesh["knots"][block], 2 * mesh["time_scale"])
        v = (caps["rows"][i]["reference"][0]*guard + Q(1,10**10))*r
        assert v <= 370 and Q(15, 2) <= geo["rows"][i]["rho_low"] / guard
        if i == 453:
            assert v <= 7 and geo["rows"][i]["rho_high"] * guard <= Q(19,2)
        accumulated += Q(1005,1000) * h * r**4
        assert accumulated <= k * Q(693,1000)
        used = Q(251,100)*Q(loads[i], 2**160) * 2**k * Q(10**10, q)
        assert 0 <= used <= 1
        if used > worst:
            worst, index = used, j
        total += q
    assert total == 39600 and Q(total,10**10) <= Q(1,200000)
    assert worst < Q(891,1000) and index == 337
    print("454 rows OK. Largest fraction of budget at reverse index", index,
          "is below 891/1000. Total cost bound", Q(total,10**10))


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--elementary", type=Path, default=here.parent / "Elementary")
    options.add_argument("--lean", type=Path, default=here.parents[2] / "Migration")
    args = options.parse_args()
    replay(args.elementary.resolve(), args.lean.resolve())

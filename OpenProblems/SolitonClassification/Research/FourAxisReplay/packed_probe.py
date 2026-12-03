"""Independently compare packed signed products and Taylor-ball certificate inequalities."""
from dataclasses import dataclass
import json
import os
from pathlib import Path
import sys

import argparse
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("traces", type=Path)
parser.add_argument("--all", action="store_true")
args = parser.parse_args()
prior = args.traces.resolve()
here = prior
portable = Path(__file__).resolve().parent
os.environ.setdefault("FOUR_AXIS_OUTPUT", str(prior))
sys.path.insert(0, str(portable))
from more_tapes import coefficients, m, polcolumn

WIDTH = 256
BASE = 1 << WIDTH
HALF = BASE // 2


def pack(digits):
    result = 0
    for digit in reversed(digits):
        result = digit + BASE * result
    return result


def read(value, count):
    for _ in range(count):
        value, digit = divmod(value + HALF, BASE)
        yield digit - HALF


@dataclass
class BallSeries:
    center: list[int]
    radius: list[int]

    @classmethod
    def from_pairs(cls, pairs):
        c, r = zip(*pairs)
        assert min(r) >= 0
        return cls(c, r)

    def plus(self, other):
        return BallSeries([a + b for a, b in zip(self.center, other.center)],
                          [a + b for a, b in zip(self.radius, other.radius)])

    def scale(self, multiplier):
        return BallSeries([multiplier * c for c in self.center],
                          [abs(multiplier) * r for r in self.radius])


def product(left, right, order, receipts):
    bound = len(left.center) * max(abs(a) + b for a, b in zip(left.center, left.radius)) * max(
        abs(a) + b for a, b in zip(right.center, right.radius))
    assert bound < HALF
    ca, ra = left.center, left.radius
    cb, rb = right.center, right.radius
    aa, ab = list(map(abs, ca)), list(map(abs, cb))
    p = pack(ca) * pack(cb)
    # Polynomial (|a|+r)(|b|+s)-|a||b| has nonnegative coefficients.
    radius_p = pack([a+b for a, b in zip(aa, ra)]) * pack([a+b for a, b in zip(ab, rb)]) - pack(aa) * pack(ab)
    c, r = list(read(p, order)), list(read(radius_p, order))
    for n in range(order):
        assert c[n] == sum(ca[j]*cb[n-j] for j in range(n+1))
        assert r[n] == sum(aa[j]*rb[n-j] + ra[j]*ab[n-j] + ra[j]*rb[n-j] for j in range(n+1))
    receipts["products"] += 1
    receipts["largest_bound_bits"] = max(receipts["largest_bound_bits"], bound.bit_length())
    return BallSeries(c, r)


def encloses_rhs(box, rhs, divisor, order, receipts, square=False):
    for n in range(order):
        den = divisor * (1 if square else n + 1)
        j = n if square else n + 1
        slack = den*box.radius[j] - abs(den*box.center[j] - rhs.center[n]) - rhs.radius[n]
        assert slack >= 0, (n, den, slack)
        receipts["inequalities"] += 1
        receipts["equalities"] += int(slack == 0)


def inspect(data, step, order, receipts, wide):
    m.N = order
    state, square = coefficients(data["steps"][step])
    columns = [polcolumn(w, state, square) for w in data["columns"][step]] if wide else []
    k, v, p, q, b, angle = map(BallSeries.from_pairs, state)
    sq = BallSeries.from_pairs(square)
    for row in [*state,square,*(r for column in columns for r in column)]:
        maximum=max(max(abs(c),r) for c,r in row)
        receipts["largest_input_bits"]=max(receipts["largest_input_bits"],maximum.bit_length())
        assert maximum<=2**115
    assert 3*(order+1)*(2**115)**2<HALF
    mul = lambda a, b: product(a, b, order, receipts)
    S = m.M
    zero = BallSeries([0]*order, [0]*order)
    identity = BallSeries([S*S] + [0]*(order-1), [0]*order)
    encl = lambda out, rhs, den: encloses_rhs(out, rhs, den, order, receipts)
    encloses_rhs(sq, mul(k, k), S, order, receipts, square=True)
    encl(k, v.scale(8), 1)
    encl(v, mul(sq, k).scale(-1).plus(p.scale(-2*S)).plus(mul(b, q).scale(-2)), 16*S)
    encl(p, mul(k, q).scale(-1), S)
    encl(q, identity.plus(mul(k, p)), S)
    encl(b, zero, 1)
    encl(angle, k, 1)
    for column in columns:
        K, V, P, Q, B, angle_direction = map(BallSeries.from_pairs, column)
        encl(K, V.scale(8), 1)
        equiv = mul(sq, K).scale(-3).plus(P.scale(-2*S)).plus(mul(b, Q).scale(-2)).plus(mul(q, B).scale(-2))
        encl(V, equiv, 16*S)
        encl(P, mul(k, Q).plus(mul(q, K)).scale(-1), S)
        encl(Q, mul(k, P).plus(mul(p, K)), S)
        encl(B, zero, 1)
        encl(angle_direction, K, 1)


def main():
    all_steps = "--all" in sys.argv
    receipts = dict(products=0, inequalities=0, equalities=0, largest_bound_bits=0,
                    largest_input_bits=0, packed_base_bits=WIDTH, grid_locations=[])
    alternating = [HALF-1, 1-HALF, -1, 0, 1-HALF, HALF-1]
    assert list(read(pack(alternating), len(alternating)+1)) == alternating + [0]
    for profile, exp in enumerate([30, 32, 35, 36]):
        for broad in [False, True]:
            data = json.loads((prior/f"profile{profile}_{exp}_{int(broad)}.json").read_bytes())
            size = len(data["steps"])
            locations=range(size) if all_steps else [0,size//2,size-1]
            for step in locations:
                inspect(data, step, 20 if broad else 26, receipts, broad)
                if not all_steps:
                    receipts["grid_locations"].append([profile, "wide" if broad else "center", step])
            if all_steps:
                receipts["grid_locations"].append([profile,"wide" if broad else "center",size])
                print(profile,broad,size,receipts["inequalities"],flush=True)
    destination="packed_probe_all.json" if all_steps else "packed_probe.json"
    (here/destination).write_text(json.dumps(receipts, indent=2)+"\n", "utf8")
    print(json.dumps(receipts), flush=True)


if __name__ == "__main__":
    main()

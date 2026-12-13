"""Conditional source budgets on all 454 reversed angular panels.

Python 3 standard library. Run without arguments from this workspace or
pass --elementary PATH/Elementary --lean PATH/Migration. No NPZ archives,
network requests or generated files. All comparisons use exact rationals.
Printed decimal upper bounds round up. Indices i are forward and j=453-i.

Write R for S times the angular defect, A for its space-time RMS and
g for the spatial tangent mean. Both measures are normalized to mass 1.
The forward increment of rho*g has norm at most rho_max*A, even on
a partial panel. The reverse sign disappears in the norm. The logarithmic
error 454/50000 is covered by 1/100. The positive Bernstein basis gives
the min and max of the four controls as lower and upper bounds. The two
fourth powers follow from 1+x <= exp(x). The upper is exactly Cubic.cap.
With G bounding |g|, B bounding RMS of the centered primitive of N*R
and C=S*G*shapeLoad, the squared ratio to period*Panel.load(i)^2 is
at most cap^3*(1+G)*(B+C)^2/load^2. The period cancels on both sides.
The allowed ratio in AngularPiece.Source is (5/4)^2.

Optional negative-order comparison. Decompose R = alpha + Q_x, with
alpha the zero Fourier mode and Q of mean zero. Then
  mean(NR) = mean(N alpha - N_x Q),
  D(NR) = N Q - mean(N Q) + D(N alpha - N_x Q).
If ||v||_2 <= 60 in space, the flux norm is at most F = ||alpha||_2
+ 60 ||Q||_2, and the direct norm is at most ||Q||_2 + c*F. The
zero-mean periodic primitive has normalized L1 to Linfinity norm at
most pi by its centered sawtooth kernel. Hence c=4 or c=7 is sufficient.
The integer transcript's frequency bands bound ||Q||_2 by summing each
nonconstant band's RMS divided by its first frequency. The alternative
spatial shape estimate uses V=max|v|, v2,w2 spatial RMS caps and
||theta_xxx||_2 <= K*w2. Then ||D H||_infty <= c*(w2^2+V^2*v2^2/2).

The script checks arithmetic conditional on the supplied angular residual
and spatial caps, the initial mean bound, the log comparison, and the
analytic inequalities above. It does not verify those premises.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import re
from runpy import run_path

N = 454
EPS = Q(1, 100)
DELTA = Q(N, 50000)
LIMIT = Q(5, 4)**2
INITIAL = Q(8*31, 10**34)


def tables(lean):
    def text(name):
        return (lean / (name + ".lean")).read_text(encoding="utf8")

    def numbers(src, name):
        body = src.split("def " + name + " : List ℕ := [", 1)[1].split("]", 1)[0]
        assert re.fullmatch(r"[\d,\s]+", body)
        return list(map(int, body.strip().split(",")))

    source = text("ScalarTable").split("def rows : List Twin := [", 1)[1].split("]", 1)[0]
    pair = r"⟨⟨(-?\d+), (-?\d+), (-?\d+), (-?\d+)⟩, ⟨(-?\d+), (-?\d+), (-?\d+), (-?\d+)⟩⟩"
    controls = []
    for line in source.strip().splitlines():
        match = re.fullmatch(pair, line.strip().removesuffix(","))
        assert match is not None
        controls.append(tuple(Q(int(x), 10**12) for x in match.groups()[:4]))
    controls.reverse()
    assert len(controls) == N and controls[0][0] == 0
    assert all(a[3] == b[0] for a, b in zip(controls, controls[1:]))
    assert all(-Q(1, 1000) <= min(e) <= max(e) <= Q(54, 100) for e in controls)
    load = numbers(text("LabelLoad"), "loadNumerators")
    assert len(load) == N
    rate = text("LabelRate")
    time_scale = int(re.search(r"def timeScale : ℕ := (\d+)", rate)[1])
    return controls, load, time_scale, numbers(rate, "knots")


def shape(V, W, J, u=16, d=Q(102, 100), constants=(7, 16, 12)):
    a, b, c = constants
    return a*J + b*V*W + c*V**3 + d*(u*(W*W + V**4/2) + V*W)


def replay(elementary, lean):
    response = run_path(str(elementary.parent / "Continuation" / "response_check.py"))
    saved = response["replay"](elementary)
    old = run_path(str(elementary / "check_tube.py"))
    assert saved["checked"]["input_sha256"] == old["FILES"]
    src, geo, caps, _, roots, mesh, _ = old["load"]()
    guard, small, scale = (old[name] for name in ("guard", "small", "scale"))
    up, root, exp_upper = (old[name] for name in ("up", "root", "exp_upper"))
    controls, loads, ts, knots = tables(lean)
    assert scale == 2**160 and guard == Q(1000001, 1000000) and small == Q(1, 10**10)
    assert ts == mesh["time_scale"] and knots == mesh["knots"] and len(knots) == N//2+1
    assert 0 < DELTA < EPS and src["bits"] == 168
    assert Q(8*1296, 10**36) <= INITIAL

    def exp_bounds(t):
        if t < 0:
            a, b = exp_bounds(-t)
            return 1/b, 1/a
        # The lower bound uses exp(t) >= (1+t/2^24)^(2^24).
        d = 1 << 24
        low = 1 + t/d
        for _ in range(24):
            y = low*low*scale
            low = Q(y.numerator//y.denominator, scale)
        return low, exp_upper(t)

    data, comparisons = {}, {}
    legacy = m = weak = INITIAL
    for i, E in enumerate(controls):
        j, side = divmod(i, 2)
        row = src["rows"][j]["sub"][side]
        ref, box, rate = geo["rows"][i], caps["rows"][i], roots["rows"][j]
        assert (ref["i"], ref["j"]) == (box["i"], box["j"]) == (j, side)
        assert src["rows"][j]["i"] == rate["i"] == j
        h = Q(knots[j+1]-knots[j], 2*ts)
        r = Q(rate["root_num"], rate["root_den"])
        lo, hi = ref["rho_low"]/guard, ref["rho_high"]*guard
        A = row["angular_rms"]*guard
        assert 0 < lo < hi and h > 0 and A > 0
        v, w, j3 = [(guard*x+small)*r**n for n, x in enumerate(box["reference"], 1)]
        H = shape(v, w, j3)
        legacy += hi*A
        G0 = up(legacy/lo)
        L = up(hi*root(hi*(1+G0))*(A+h*G0*H))
        assert L*scale == loads[i] and L > 0

        cap = 8/(1-(max(E)+EPS)/4)**4
        floor = 8*(1+(min(E)-EPS)/4)**4
        lower = 8*exp_bounds(min(E)-DELTA)[0]
        upper = 8*exp_bounds(max(E)+DELTA)[1]
        assert Q(15, 2) <= floor <= lower <= upper <= cap <= 15
        # Round the cumulative sum up to prevent denominator growth.
        m = up(m + cap*A)
        G = up(m/floor)
        assert G < Q(1, 100)
        C = h*G*H

        def record(name, value):
            data.setdefault(name, []).append(value)

        def test(name, B, C, g=G, radius=cap, split=False, metric=None):
            assert B >= 0 and C >= 0 and 0 <= g <= Q(1, 100) and radius >= cap
            z = 1+g if metric is None else metric
            assert z >= 1+g
            sq = 2*(B*B+C*C) if split else (B+C)**2
            comparisons.setdefault(name, []).append(radius**3*z*sq/L**2)

        for name, x in (("cap", cap), ("floor", floor), ("rho_upper", upper),
                        ("rho_lower", lower), ("cap_over_old", cap/hi), ("old_over_floor", lo/floor),
                        ("load", L), ("angular", A), ("G_legacy", G0), ("G", G),
                        ("closing", C), ("closing_fraction", C/(A+C)), ("shape", H),
                        ("angular_over_load_sq", cap**3*(1+G)*A*A/L**2),
                        ("closing_over_load_sq", cap**3*(1+G)*C*C/L**2)):
            record(name, x)
        test("angular_original", A, C)
        test("angular_direct_2", 2*A, C)
        test("angular_square_split", A, C, split=True)
        test("angular_direct_6_over_5", Q(6, 5)*A, C)
        test("angular_direct_49_over_40", Q(49, 40)*A, C)
        test("angular_direct_49_over_40_metric", Q(49, 40)*A, C, metric=Q(101, 100))
        test("angular_metric_101_over_100", A, C, metric=Q(101, 100))
        test("angular_U_factor_2", A, h*G*shape(v, w, j3, d=2))
        test("angular_U_primitive_2", A, h*G*shape(v, w, j3, u=2))
        test("angular_round_shape", A, h*G*shape(v, w, j3, 7, 2, (8, 20, 16)))
        gfix = up(m/Q(15, 2))
        test("angular_floor_7_5", A, h*gfix*H, g=gfix)

        bands = row["bands"]
        assert (bands[0]["low"], bands[0]["high"]) == (0, 1)
        assert all(b["low"] < b["high"] and b["rms"] >= 0 for b in bands)
        assert all(a["high"] == b["low"] for a, b in zip(bands, bands[1:]))
        assert bands[-1]["high"] == 5*row["K"]+1
        alpha = guard*bands[0]["rms"]
        Qr = guard*sum(b["rms"]/b["low"] for b in bands[1:])
        V, v2, w2 = (guard*row[k] for k in ("V", "V_L2", "W_L2"))
        assert 0 < v2 <= 60 and V > 0 and w2 > 0
        F = alpha+60*Qr
        weak = up(weak + 15*F)
        gw = up(weak/Q(15, 2))
        assert gw < Q(1, 100)
        record("alpha", alpha)
        record("Q_rms", Qr)
        record("flux", F)
        record("G_weak", gw)
        record("G_weak_over_old", gw/G0)
        record("v2", v2)
        test("weak_original_shape", Qr+4*F, h*gw*H, gw, 15)
        # The following uses only the source row for the angular estimates.
        # j2 <= K*w2 by finite Fourier support. The three geometric constants
        # 7,16,12 and the U coefficient 1.02 are rounded outwards.
        for c in (4, 7):
            B = Qr+c*F
            Hw = 8*row["K"]*w2 + 16*V*w2 + 16*V**2*v2 + 2*(c*(w2**2+V**2*v2**2/2)+V*w2)
            Cw = h*gw*Hw
            record("weak_direct_"+str(c), B)
            record("weak_closing_"+str(c), Cw)
            test("weak_source_"+str(c), B, Cw, gw, 15)
            test("weak_split_"+str(c), B, Cw, gw, 15, split=True, metric=Q(101, 100))

    def decimal(number, digits=40, low=False):
        value = number*10**digits
        k = value.numerator//value.denominator if low else -((-value.numerator)//value.denominator)
        a, b = divmod(k, 10**digits)
        return f"{a}.{b:0{digits}d}"

    def mark(xs, low=False):
        assert len(xs) == N
        v = min(xs) if low else max(xs)
        i = xs.index(v)
        return {"lower" if low else "upper": decimal(v, low=low), "forward":i, "reverse":N-1-i}

    def report(xs):
        i = xs.index(max(xs))
        bad = [j for j, v in enumerate(xs) if v > LIMIT]
        return dict(max_ratio=decimal(root(xs[i]), 18), forward=i, reverse=N-1-i,
                    failed_rows=len(bad), first_failed=bad[0] if bad else None)

    assert max(comparisons["angular_original"]) < LIMIT
    assert max(comparisons["weak_split_7"]) < LIMIT
    return dict(scope="Conditional rational source comparison. RMS ratios must be <= 1.25.",
                rows=N, hashes=old["FILES"],
                lean_sha256={name:sha256((lean/name).read_bytes()).hexdigest()
                             for name in ("LabelLoad.lean", "LabelRate.lean", "ScalarTable.lean")},
                load_numerators_matched=N, minima={k:mark(data[k], True) for k in
                    ("floor","rho_lower","angular","load")},
                maxima={k:mark(v) for k,v in data.items()},
                tests={k:report(v) for k,v in comparisons.items()})


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    here = Path(__file__).resolve().parent
    project = here.parents[2] / "outputs" / "open-problems" / "Migration"
    if here.parent.name == "UnforcedFlow":
        project = here.parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elementary", type=Path, default=project/"Research"/"UnforcedFlow"/"Elementary")
    parser.add_argument("--lean", type=Path, default=project/"Migration")
    args = parser.parse_args()
    print(json.dumps(replay(args.elementary, args.lean), indent=2))


if __name__ == "__main__":
    main()

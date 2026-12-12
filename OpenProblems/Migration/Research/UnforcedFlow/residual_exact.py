"""Integer Laurent product check for the first archived native-time slab."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
root = here.parents[2]
if (root / "work/pydeps").is_dir():
    sys.path.insert(0, str(root / "work/pydeps"))
from flint import fmpz_poly


M = 3697
J = 10
D = 2**58


def source(path):
    text = path.read_text("utf-8")
    assert "def angle : List Raw := angleBins.flatten" in text
    assert "def angleBins := [" + ",".join(f"angleT{i}" for i in range(J+1)) + "]" in text
    rows = {}
    for t in range(J+1):
        bits = re.search(rf"^def angleT{t} : List Raw := (.*)$", text, re.M)[1].split(" ++ ")
        assert bits[-1] == "[]"
        for name in bits[:-1]:
            values = re.search(rf'^def {name} : List Raw := rawSlice% {t} "([^"]+)"$', text, re.M)[1]
            for item in values.split():
                n, r, b = map(int, item.split(","))
                assert 0 <= n <= M and (t, n) not in rows
                assert n or b == 0
                scale = 1 if t else 2
                rows[t, n] = scale*r, scale*b
                if n:
                    rows[t, -n] = scale*r, -scale*b
    return rows


def pair(data):
    r, i = zip(*data)
    return fmpz_poly(list(r)), fmpz_poly(list(i))


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, s):
    return a[0]*s, a[1]*s


def shift(a, s):
    return a[0].left_shift(s), a[1].left_shift(s)


def times(a, b):
    p, q = a[0]*b[0], a[1]*b[1]
    return p-q, (a[0]+a[1])*(b[0]+b[1])-p-q


def product(a, b):
    """One row for each nonnegative time frequency. The negative row is identical."""
    out = [(fmpz_poly(), fmpz_poly())] * (len(a)+len(b)-1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            if a is b and k < j:
                continue
            z = times(x, y)
            if a is b and k != j:
                z = scale(z, 2)
            out[j+k] = plus(out[j+k], z)
            if j and k:
                t = abs(j-k)
                out[t] = plus(out[t], z if t else scale(z, 2))
    return out


def primitive(p):
    def div_at(n):
        if n == 0:
            return 0, 0
        r = int(p[0][n+4*M])
        i = int(p[1][n+4*M])
        return i//n, (-r)//n
    return pair(div_at(n) for n in range(-4*M, 4*M+1))


def bounds(p):
    l1 = 0
    overlap = 0
    for j in range(max(len(p[0]), len(p[1]))):
        a, b = abs(int(p[0][j])), abs(int(p[1][j]))
        l1 += a+b
        overlap += min(a, b)
    return l1, 2*l1-overlap


def clock_rates():
    """Copy the recurrence in rateHarmonic, with both signs of each mode."""
    rates = [{}, {0: 2**44}]
    for j in range(2, J+1):
        d = {}
        for k in range(1-j, j):
            r = (2**44 if abs(k) == j-1 else 0)
            r += rates[j-1].get(k-1, 0) + rates[j-1].get(k+1, 0)
            r -= rates[j-2].get(k, 0)
            if r:
                d[k] = r
        assert d == {k: (2**44)*j for k in range(1-j, j, 2)}
        rates.append(d)
    return rates


def run(path):
    raw = source(path)
    rates = clock_rates()
    def coefficients(t, order):
        for n in range(-M, M+1):
            a, b = raw.get((t, n), (0, 0))
            if order == 1:
                yield -n*b, n*a
            elif order == 2:
                yield -n*n*a, -n*n*b
            elif order == 4:
                a, b = (n**4)*a, (n**4)*b
                for j in range(t+1, J+1, 2):
                    c, d = raw.get((j, n), (0, 0))
                    a += 2*rates[j][t]*c
                    b += 2*rates[j][t]*d
                yield a, b
    v, w, left = [[pair(coefficients(t, k)) for t in range(J+1)] for k in (1, 2, 4)]
    mv = sum((2 if t else 1)*bounds(row)[0] for t, row in enumerate(v))
    print("Differentiated", len(raw), "signed spatial entries", flush=True)
    v2, w2 = product(v, v), product(w, w)
    print("Squares", flush=True)
    v4 = product(v2, v2)
    print("Fourth power", flush=True)
    for t, row in enumerate(w2):
        v4[t] = plus(v4[t], shift(scale(row, -2*D**2), 2*M))
    # One primitive of 2 D^2 W^2 - V^4. Its denominator is 2 D^4.
    prim = [primitive(scale(row, -1)) for row in v4]
    del v4, w2
    print("Primitive", flush=True)
    cubic = product(v2, w)
    residual = product(v, prim)
    print("Products", flush=True)
    for t, row in enumerate(cubic):
        residual[t] = plus(residual[t], shift(scale(row, -5*D**2), 2*M))
    for t, row in enumerate(left):
        residual[t] = plus(residual[t], shift(scale(row, -2*D**4), 4*M))
    assert len(residual) == 5*J+1
    assert all(max(len(a), len(b)) <= 10*M+1 for a, b in residual)
    per_time = [list(bounds(row)) for row in residual]
    mass = [sum((2 if t else 1)*z[k] for t, z in enumerate(per_time)) for k in (0, 1)]
    # The only approximation is the two integer divisions on each primitive entry.
    # Each component has error below 1, at most two per complex entry in l1.
    rounding = 2*(8*M+1)*(8*J+1)*mv
    den = 2*D**5
    assert mass[1]+2*rounding < 2*den*41
    doc = dict(archive_sha256=hashlib.sha256(path.read_text("utf8").encode("utf8")).hexdigest(),
        time_order=J, space_order=M, input_denominator=D, residual_denominator=den,
        first_derivative_numerator_mass=mv, rounding_numerator=rounding,
        residual_taxicab_numerator=mass[0], twice_majorant_numerator=mass[1],
        time_rows_nonnegative=per_time,
        upper_millionths=(10**6*(mass[1]+2*rounding)+2*den-1)//(2*den))
    print("Upper bound in millionths", doc["upper_millionths"], flush=True)
    return doc


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O (assertions are required).")
    default = here.parents[1] / "Migration/FourierEarly000Angle.lean"
    if not default.exists():
        default = root / "outputs/open-problems/Migration/Migration/FourierEarly000Angle.lean"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?", default=default)
    parser.add_argument("--write", action="store_true", help="replace the local summary")
    args = parser.parse_args()
    result = run(args.source)
    summary = here / "residual_exact.json"
    if args.write:
        summary.write_bytes((json.dumps(result, indent=2)+"\n").encode("utf-8"))
    else:
        assert result == json.loads(summary.read_bytes())
        print("All recorded masses agree.")

"""An independent check using ordinary integer coefficient arrays.

No Lean or third-party packages are needed for this optional check. The actual
proof uses the Lean kernel and evaluates the same polynomials at a large integer.
Here we instead multiply them by literal convolution. Every test uses integers
or fractions. Pass a path to Coefficients.lean to check another copy.
"""
from fractions import Fraction as Rat
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
source = (Path(sys.argv[1]) if len(sys.argv) > 1 else
          Path(__file__).resolve().parents[2] / "CentroidEscape/Intrinsic/Coefficients.lean")
data = source.read_text(encoding="utf-8")
raw = re.findall(r"def row(\d+) : List ℤ := \[([^]]+)\]", data)
rows = [[int(z.strip(), 0) for z in text.split(",")] for i, text in raw]
scalars = [int(n) for n in re.findall(r" : Lines := ⟨[^⟩]+, (-?\d+)⟩", data)]
q = 2**144
assert [int(i) for i, _ in raw] == list(range(20)) and len(scalars) == 4
assert [len(y) for y in rows] == [313]*5 + [185]*15
assert all(sum(map(abs, y)) <= 5*q for y in rows) and max(map(abs, scalars)) <= 10*q


# The middle entry of each list is the constant Laurent coefficient.
def lift(y):
    return y[:0:-1] + [2*y[0]] + y[1:]


def dx(y):
    n = len(y)-1
    r = [0]*(2*n+1)
    for j, a in enumerate(y):
        for i in range(1-j, j, 2):
            r[n+i] += j*a
    return r


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def combine(*terms):
    size = max(len(a) for _, a in terms)
    out = [0]*size
    for scale, a in terms:
        for i, x in enumerate(a, (size-len(a))//2):
            out[i] += scale*x
    assert out == out[::-1]
    return out


def sq(a):
    return sum(t*t for t in a)


# Divide each numerator below by 2*q**3 to obtain the vector field.
v = [lift(y) for y in rows]
k, p, f, g, angle = v[:5]
k2 = mul(k, k)
rhs = [combine((2*q*q, p)), combine((2*q*q, f), (-1, mul(k2, k))),
       combine((2*q, mul(k, g))),
       combine((2*q*q, [scalars[0]]), (-2*q, mul(k, f))),
       combine((2*q*q, k))]
for j in (1, 2, 3):
    a, b, c, d, e = v[5*j:5*j+5]
    rhs += [combine((2*q*q, b)), combine((2*q*q, c), (-3, mul(k2, a))),
            combine((2*q, mul(a, g)), (2*q, mul(k, d))),
            combine((2*q*q, [scalars[j]]), (-2*q, mul(a, f)), (-2*q, mul(k, c))),
            combine((2*q*q, a))]
for i, (y, h) in enumerate(zip(rows, rhs, strict=True)):
    residual = combine((16*q*q, dx(y)), (-15, h))
    assert sq(residual)*10**(64 if i < 5 else 32) <= (16*q**3)**2
    assert sum(map(abs, residual))**2 < 2**1023
stress = combine((8*q*q, [1]), (-3, k2))
assert sq(stress) + 16*q*q*(sq(f)+sq(g)) <= 112*q**4


def evaluate(y, x):
    a, b = Rat(2), Rat(x)
    value = Rat(0)
    for coef in y:
        value += coef*a
        a, b = b, x*b-a
    return value/q


for j in range(4):
    for i in (1, 3, 4):
        assert evaluate(rows[5*j+i], -2) == 0
target = [1, 3, 4]
ends = [[evaluate(rows[5*j+i], 2) for i in target] for j in range(4)]
assert max(map(abs, ends[0][:2])) <= Rat(1, 10**18)
assert 31415926535897932384 <= 10**19*ends[0][2] <= 31415926535897932385
for j in range(3):
    for i in range(3):
        assert abs(ends[j+1][i]-int(i == j)) <= Rat(1, 100)
assert 99*q <= 100*scalars[0] and 1000*scalars[0] <= 999*q
assert evaluate(rows[2], -2) >= Rat(1351, 1000)
F, G, theta = [evaluate(rows[i], Rat(3, 16)) for i in (2, 3, 4)]
assert 100*F >= 191 and 1 <= G <= Rat(7, 5) and 301 <= 1000*theta <= 309
print("Exact convolution passed for 20 residuals, the mean square, endpoints and observations.")

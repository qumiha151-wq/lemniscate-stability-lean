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
          Path(__file__).resolve().parents[2] / "LengthGrowth/Barrier/Coefficients.lean")
data = source.read_text(encoding="utf-8")
raw = re.findall(r"def c(\d+) : List ℤ := \[([^]]+)\]", data)
rows = [[int(z.strip(), 0) for z in text.split(",")] for i, text in raw]
scalars = [int(n) for n in re.findall(r" : Lines := ⟨[^⟩]+, (-?\d+)⟩", data)]
q = 2**129
assert [int(i) for i, _ in raw] == list(range(13)) and len(scalars) == 3
assert [len(y) for y in rows] == [577]*4 + [465]*8 + [353]
assert all(sum(map(abs, y)) <= 4*q for y in rows) and max(map(abs, scalars)) <= 8*q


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


ell = [4, 12, 4]  # 12+4*x, x=z+1/z
v = [lift(y) for y in rows]
k, p, f, g = v[:4]
k2 = mul(k, k)
rhs = [combine((2*q*q, p)), combine((2*q*q, f), (-1, mul(k2, k))),
       combine((2*q*q, [scalars[0]]), (2*q, mul(k, g))),
       combine((q**3, [1]), (-2*q, mul(k, f)))]
for j in (1, 2):
    a, b, c, d = v[4*j:4*j+4]
    rhs += [combine((2*q*q, b)), combine((2*q*q, c), (-3, mul(k2, a))),
            combine((2*q*q, [scalars[j]]), (2*q, mul(a, g)), (2*q, mul(k, d))),
            combine((-2*q, mul(a, f)), (-2*q, mul(k, c)))]


def test(i, h, d):
    residual = combine((d//q, dx(rows[i])), (-1, mul(ell, h)))
    assert sq(residual)*10**56 <= d*d
    assert sum(map(abs, residual))**2 < 2**1663


for i, h in enumerate(rhs):
    test(i, h, 2*q**3)
scale = 9*10**24
D = combine((3*q*q, [1]), (-2, k2))
S = combine(*[(1, mul(t, t)) for t in v[4:12]])
mu = combine(((scale//3+scale//9+scale//1000)*q**4, [1]),
             (scale//16, mul(D, D)), (scale*q**2//4, mul(f, f)), (scale*q**2//4, mul(g, g)))
budget = combine((1, mul(mu, v[-1])), (1024*9*(scale//10**16)*q**3, S), (36*q**5, [1]))
test(12, budget, scale*q**5)

# Values at both ends, and the affine part of the target at s=48.
slope = [-809035527403023281106366189113116557190*2, -33079*2**89, -1691909*2**89]
freq = [39144488583636033607224698318675318085*2, -1473659*2**89, -181365*2**89]
assert freq == scalars
left = [2*sum(z*(-1)**j for j, z in enumerate(y)) for y in rows]
right = [2*sum(y) for y in rows]
assert left[:-1] == [z for p0 in slope for z in (0, p0, 0, 0)]
assert 0 < left[-1] and right[-1]*10**9 < q
vectors = [[*right[4*i:4*i+4], freq[i]] for i in range(3)]
terminal = source.with_name("Terminal.lean").read_text(encoding="utf-8")
assert [u for y in vectors for u in y] == [
    2*int(n) for n in re.findall(r"(-?\d+) / 2\^128", terminal)[:15]]


def plane(t):
    a, b, c, d = t
    return (Rat(-18162*a + 57913*b, 100000)+c,
            Rat(-87855*a - 51701*b, 100000)+d)


X, A, B = [[Rat(z, q) for z in v] for v in vectors]
X = [X[0]-1, X[1], X[2]-Rat(1, 2), X[3]+X[4]]
assert max(map(abs, X)) <= Rat(35, 10**7)
assert max(map(abs, plane(X))) <= Rat(1, 10**10)
for j, v in enumerate((A, B)):
    u = plane(v[:3]+[v[3]+v[4]])
    assert max(map(abs, v)) <= 1 and abs(v[4]) <= Rat(1, 2)
    assert max(abs(z-int(i == j)) for i, z in enumerate(u)) <= Rat(1, 2000)
print("Direct integer convolution passed for all 13 residuals, endpoints and terminal plane.")

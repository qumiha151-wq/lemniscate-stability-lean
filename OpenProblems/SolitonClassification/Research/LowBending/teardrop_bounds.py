"""Outward-rounded rational Riemann sums for the elastic two-teardrop."""
from dataclasses import dataclass
from math import factorial, isqrt

SCALE = 1 << 60


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __add__(a, b):
        return Interval(a.lo + b.lo, a.hi + b.hi)

    def __neg__(a):
        return Interval(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-b)

    def __mul__(a, b):
        z = [x*y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return Interval(min(z)//SCALE, -((-max(z))//SCALE))

    def reciprocal(a):
        assert a.lo > 0
        return Interval(SCALE**2 // a.hi, -((-SCALE**2)//a.lo))

    def sqrt(a):
        assert a.lo >= 0
        return Interval(isqrt(a.lo*SCALE), isqrt(a.hi*SCALE)+1)


def q(a, b=1):
    return Interval((a*SCALE)//b, -((-a*SCALE)//b))


def atan(x):
    # At nonnegative x < 1 the exact value lies between adjacent partial sums.
    assert 0 <= x.lo <= x.hi < SCALE
    power = x
    xx = x*x
    total = q(0)
    for j in range(40):
        total = total + q((-1)**j, 2*j+1)*power
        power = power*xx
    return Interval(total.lo, (total + q(1,81)*power).hi)


def sine(x):
    assert 0 <= x.lo <= x.hi < 3*SCALE
    # Taylor through degree 13, with absolute Lagrange remainder |x|^14 / 14!.
    xx = x*x
    y = q(1, factorial(13))
    for j in reversed(range(6)):
        y = q((-1)**j, factorial(2*j+1)) + xx*y
    bound = q(3**14, factorial(14)).hi
    partial = x*y
    return Interval(partial.lo-bound, partial.hi+bound)


def integrals(m):
    b = q(1,2)*pi + atan((q(2)*m-q(1)).sqrt())
    n = 2048
    delta = q(1,n)*b
    g = length = c = q(0)
    for i in range(n):
        x = Interval(i*SCALE, (i+1)*SCALE) * delta
        sinx = sine(x)
        ss = sinx*sinx
        v = (q(1)-m*ss).sqrt().reciprocal()
        length = length+v
        c = c+(q(1)-ss)*v
        g = g+(q(1)-q(2)*m*ss)*v
    return g*delta, length*delta, c*delta


if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
pi = q(16)*atan(q(1,5))-q(4)*atan(q(1,239))
low = q(18,25)
high = q(37,50)
fl, ll, cl = integrals(low)
fh, lh, ch = integrals(high)
assert fl.lo > 0 > fh.hi
lower = q(64)*low*ll*cl
upper = q(64)*high*lh*ch
assert lower.lo > 139*SCALE and upper.hi < 154*SCALE
assert (q(36)*pi).hi < 139*SCALE and (q(16)*pi*pi).lo > 154*SCALE
for name, interval in [("f(18/25)",fl), ("f(37/50)",fh),
                       ("Comparison at 18/25",lower), ("Comparison at 37/50",upper)]:
    print(name, interval.lo, interval.hi, "denominator", SCALE)
print("36 pi < 139 < C_2T < 154 < 16 pi squared")

"""Exact rational Fourier bounds for a closed turning-zero initial immersion."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run the verifier with Python assertions enabled.")


class Interval:
    def __init__(self, lo=0, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __mul__(self, other):
        bounds = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(bounds), max(bounds))

    def scale(self, factor):
        return self * Interval(factor)

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))


def add(p, q):
    return {n: p.get(n, Interval()) + q.get(n, Interval()) for n in p.keys() | q.keys()}


def multiply(p, q):
    out = {}
    for n, x in p.items():
        for m, y in q.items():
            out[n + m] = out.get(n + m, Interval()) + x * y
    return out


def scale(p, c):
    return {n: a.scale(c) for n, a in p.items()}


def w1(p):
    return sum((1 + abs(n)) * x.magnitude() for n, x in p.items())


def angular_fields(a, higher_modes):
    modes = {1: a, **{n: c if isinstance(c, Interval) else Interval(c)
                     for n, c in higher_modes.items()}}
    phase = {sign * n: coefficient.scale(Q(sign, 2))
             for n, coefficient in modes.items() for sign in (-1, 1)}
    k = {n: c.scale(n) for n, c in phase.items()}
    k2 = multiply(k, k)
    f = add({n: c.scale(-n*n) for n, c in k.items()}, scale(multiply(k, k2), Q(1, 2)))
    kf = multiply(k, f)
    iu = {n: c.scale(Q(-1, n)) for n, c in kf.items() if n}
    ih = add({n: c.scale(n) for n, c in f.items()}, multiply(iu, k))
    product_rate = k2[0].scale(Q(1, 2)) * kf[0] + multiply(f, f)[0].scale(-1)
    return phase, ih, product_rate


order = 31


def exp_poly(phase):
    term = {0: Interval(1)}
    result = term
    for j in range(1, order+1):
        term = scale(multiply(term, phase), Q(1, j))
        result = add(result, term)
    # The (1+|n|)-weighted Wiener norm is submultiplicative. The successive
    # remainder terms have ratio at most w1(phase)/(order+2).
    bound = w1(phase)
    assert bound < order+2
    tail = bound**(order+1) / factorial(order+1) / (1-bound/(order+2))
    return result, tail


def rates(a, modes):
    phase, ih, product_rate = angular_fields(a, modes)
    tangent, error = exp_poly(phase)
    dt = multiply(ih, tangent)
    half_rate = Interval()
    half = Interval()
    for n, coefficient in tangent.items():
        half_rate = half_rate + (coefficient*dt.get(n, Interval())).scale(2*abs(n))
        half = half + (coefficient*coefficient).scale(abs(n))
    # Each bilinear weighted Fourier pairing is bounded by the product of
    # the two weighted Wiener norms.
    remainder = error * (2*w1(tangent)+error)
    half = half + Interval(-remainder, remainder)
    diff_remainder = 2*remainder*w1(ih)
    half_rate = half_rate + Interval(-diff_remainder, diff_remainder)
    curvature = {n: c.scale(n) for n, c in phase.items()}
    twice_e = multiply(curvature, curvature)[0]
    ratio_rate_numerator = twice_e*half_rate + (half*product_rate).scale(-1)
    return product_rate, half_rate, ratio_rate_numerator


def seed(a0, a1, modes):
    for endpoint, sign in [(a0, 1), (a1, -1)]:
        phase, _, _ = angular_fields(Interval(endpoint), modes)
        polynomial, error = exp_poly(phase)
        sided = polynomial[0].scale(sign)
        assert sided.lo > error
        print("closure sign and rigorous signed margin", sign, float(sided.lo-error))
    product_rate, half_rate, ratio_rate = rates(Interval(a0, a1), modes)
    print("product rate divided by (2*pi)^2", float(product_rate.lo), float(product_rate.hi))
    print("total half-order tangent energy rate", float(half_rate.lo), float(half_rate.hi))
    return product_rate, half_rate, ratio_rate


positive, increasing, _ = seed(Q(2382399, 10**6), Q(2382400, 10**6), {3: Q(3, 50)})
assert positive.lo > Q(9, 100) and increasing.lo > Q(1, 4)
positive, decreasing, _ = seed(Q(23911894, 10**7), Q(23911895, 10**7),
                            {3: Q(35984, 10**6), 5: Q(119, 10**5)})
assert positive.lo > Q("0.000235") and decreasing.hi < -Q("0.0002375")

# A continuous family with zero derivative of H/sqrt(EL) at an increasing
# product record. The angular closure equations at b0 and b1 bracket a
# unique real root for every b between them.
b0, b1, c5 = Q("0.036026"), Q("0.036032"), Q("0.00119")
left_root = (Q("2.39117382"), Q("2.39117384"))
right_root = (Q("2.39117158"), Q("2.39117161"))
_, _, left_rate = seed(*left_root, {3: b0, 5: c5})
_, _, right_rate = seed(*right_root, {3: b1, 5: c5})
print("ratio numerator endpoint bounds", float(left_rate.hi), float(right_rate.lo))
assert left_rate.hi < -Q("0.00006365") and right_rate.lo > Q("0.00007023")
enclosing_a = Interval(right_root[0], left_root[1])
phase, _, product_rate = angular_fields(enclosing_a, {3: Interval(b0, b1), 5: c5})
print("product rate on full interpolation box", float(product_rate.lo))
assert product_rate.lo > Q("0.0003599")
tangent, error = exp_poly(phase)
for n in (1, 3):
    # zeroth coefficient of ((exp(inx)-exp(-inx))/2)*exp(i*theta)
    derivative = (tangent[-n] + tangent[n].scale(-1)).scale(Q(1, 2))
    print("upper bound on closure derivative", n, float(derivative.hi+error))
    assert derivative.hi + error < {1: -Q("0.5285"), 3: -Q("0.1967")}[n]
print("All rational inequalities passed.")

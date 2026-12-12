"""Exact algebra for Sections 2 and 3 of SelectedEccentricity.md.

Run with Python 3.9 or newer. Uses only the standard library. This checks the
polynomial equalities and reductions. The analytic arguments for averaging,
shooting, period, and embeddedness are in the accompanying manuscript.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

# Formal scalar variables g = gamma, h = mean(r^2), i = imaginary unit.
# U and v parametrize the fast oscillator, r' = U^2/2 - g, mean(r) = 0.
# x + i*y = Y/Pi gives the two dimensionless slow components.
NAMES = "xyUvrghi"
IV, II = NAMES.index("v"), NAMES.index("i")


class Poly(dict):
    """Sparse polynomials over the rationals, reduced by i^2 and v^2."""

    def __init__(self, a=0):
        if isinstance(a, dict):
            super().__init__((key, val) for key, val in a.items() if val)
        elif isinstance(a, str) and a in NAMES:
            super().__init__({tuple(int(c == a) for c in NAMES): F(1)})
        else:
            super().__init__({(0,) * len(NAMES): F(a)} if a else {})

    def __add__(self, other):
        out = defaultdict(F, self)
        for key, value in Poly(other).items():
            out[key] += value
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) + (-self)

    def __truediv__(self, integer):
        return self * F(1, integer)

    def __mul__(self, other):
        out = defaultdict(F)
        for m, p in self.items():
            for n, q in Poly(other).items():
                key = list(a + b for a, b in zip(m, n))
                value = p * q
                if key[II] == 2:
                    key[II] = 0
                    value = -value
                if key[IV] == 2:
                    # Replace v^2 by 1 - U^4/4.
                    key[IV] = 0
                    out[tuple(key)] += value
                    value *= F(-1, 4)
                    key[NAMES.index("U")] += 4
                out[tuple(key)] += value
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(n)
        out = Poly(1)
        for _ in range(n):
            out = out * self
        return out

    def d(self, name):
        idx = NAMES.index(name)
        out = defaultdict(F)
        for key, val in self.items():
            power = key[idx]
            if power:
                k = list(key)
                k[idx] -= 1
                out[tuple(k)] += val * power
        return Poly(out)

    def show(self):
        parts = []
        for key, coef in sorted(self.items(), reverse=True):
            term = "*".join(a if b == 1 else f"{a}^{b}"
                            for a, b in zip(NAMES, key) if b)
            parts.append(f"{coef}*{term}" if term else str(coef))
        return " + ".join(parts).replace("+ -", "- ") or "0"


def check(name, lhs, rhs):
    difference = Poly(lhs) - Poly(rhs)
    if difference:
        raise ArithmeticError(name + " has residual " + difference.show())


x, y, U, v, r, g, h, i = map(Poly, NAMES)
u, z, G, J3 = U**2 / 2, x + i*y, U*v, U**3
c = 3*g


def phase_derivative(f):
    # This derivation preserves the relation v^2 = 1 - U^4/4.
    return f.d("r")*(u-g) + f.d("U")*v - f.d("v")*U*u


@lru_cache(None)
def M(j):
    # M_j = mean(u^j). Integrate (G u^k)' with k = j - 2.
    if j == 0:
        return Poly(1)
    if j == 1:
        return g
    return M(j-2)*F(2*j-3, 2*j-1)


def rGu(j):
    # Integrate (r u^(j+1))' to get mean(r G u^j).
    return -(M(j+2) - g*M(j+1))/(j+1)


def fast_mean(f):
    out = Poly()
    for key, coeff in f.items():
        a, b, m, n, l, pg, ph, pi = key
        # Half-period shift negates U,v. Time reversal negates v,r.
        if (m+n) % 2 or (n+l) % 2:
            continue
        if n == 1 and l == 1:
            # U^(2j+1) v = 2^j G u^j.
            j = (m-1)//2
            moment = 2**j * rGu(j)
        elif n == 0 and l == 0:
            moment = 2**(m//2) * M(m//2)
        elif n == 0 and l == 2 and m in (0, 2, 4):
            # mean(r^2) by definition. Integrate (r^3)' and (r^2 G)'.
            moments = (h, g*h, (h+2*(rGu(1)-g*rGu(0)))/3)
            moment = 2**(m//2) * moments[m//2]
        else:
            raise ValueError(f"Unexpected fast moment {(m, n, l)}")
        out += coeff * moment * x**a * y**b * g**pg * h**ph * i**pi
    return out


L = x*v + y*u
lam, mu = -v*L, -u*L
X1 = u - y*u*L + x*v*L/2
X2 = -v + x*u*L + y*v*L/2


def D(m, f):
    return (X1*f.d("x") + X2*f.d("y") + (m*lam+2*i*mu)*f
            + U*L*phase_derivative(f)/2)


# Check the mean field, the complex drift, and the first periodic correction.
check("mean X1", fast_mean(X1), g+(x**2-y**2)/3)
check("mean X2", fast_mean(X2), 2*x*y/3)
check("mean lambda", fast_mean(lam), -2*x/3)
check("mean mu", fast_mean(mu), -y/3)
f0 = c + z**2
f1 = (-2*z*r + 2*i*z*U
      + c*((G/3+i*J3/3)*x + (J3/6-2*i*G/3)*y))
check("D_1 f0", D(1, f0), c*(-v-2*i*u)*L + 2*z*(u-i*v))
check("first primitive", phase_derivative(f1), -D(1, f0))
check("mean f1", fast_mean(f1), 0)
D0 = D(0, f1)
check("mean D_0 f1", fast_mean(D0), 0)

# Average D_{-1} f2 by parts with f2' = -D0. The derivative in phi
# contributes -(UL/2)' to the coefficient of f2.
B = -lam + 2*i*mu - phase_derivative(U*L/2)
check("B", B, x*(1+u**2)/2 - y*u*v/2 - 2*i*u*L)
H1 = r + (x**2/2+y**2)*G/3 - x*y*J3/12
H2 = -U + (x**2+y**2/2)*J3/6 - x*y*G/6
H3 = -x*G/6 - y*J3/12 - i*x*J3/3 + 2*i*y*G/3
for name, primitive, field in [("H1", H1, X1), ("H2", H2, X2), ("H3", H3, B)]:
    check(name + " derivative", phase_derivative(primitive), field-fast_mean(field))
    check(name + " mean", fast_mean(primitive), 0)
S = fast_mean(H1*D0.d("x") + H2*D0.d("y") + H3*D0)

# The table printed in (7) enters only now, as a comparison.
A1 = -4*h/3 - 2*g + 58*g**3/15
A2 = F(1, 3) + 9*g**2/5
A3 = F(5, 18) + 9*g**2/10
B1 = -g/3 - 3*g**3
B2 = F(2, 9) - 12*g**2/5
B3 = F(1, 6) - 43*g**2/30
check("table (7)", S, x*(A1+A2*x**2+A3*y**2) + i*y*(B1+B2*x**2+B3*y**2))
print("Second phase mean from (8) =", S.show())


def trig_mean(s, k):
    """Mean of sin(theta)^s cos(theta)^k around a full revolution."""
    if s % 2 or k % 2:
        return F(0)
    a, b = s//2, k//2
    return F(factorial(2*a)*factorial(2*b),
             4**(a+b)*factorial(a)*factorial(b)*factorial(a+b))


def ellipse_mean(poly):
    # Average (cos theta + i sin theta) S for theta = 2 psi.
    # In this function the output formal letters x,y represent a0,d0.
    # Substitute input x = a0 sin(theta), y = -d0 + a0 cos(theta).
    a0, d0 = x, y
    result = Poly()
    for key, coeff in poly.items():
        a, b, m, n, l, pg, ph, pi = key
        if m or n or l:
            raise ValueError("Fast variables left in the second mean")
        for k in range(b+1):
            moment = trig_mean(a, k+1) + i*trig_mean(a+1, k)
            result += (coeff * comb(b, k) * g**pg * h**ph * i**pi
                       * a0**(a+k) * (-d0)**(b-k) * moment)
    reduced = Poly()
    for key, coeff in result.items():
        a, b, m, n, l, pg, ph, pi = key
        if b % 2:
            raise ValueError("Unexpected odd power of d0")
        reduced += coeff*g**pg*h**ph*i**pi*a0**a*(a0**2+c)**(b//2)
    return reduced


# Last check uses the actual cubic S computed above, not its printed table.
a0 = x
Q = -2*h/3 - 14*g**3/3 + (F(23, 36)-7*g**2/4)*a0**2
check("equations (1) and (9)", ellipse_mean(S), i*a0*Q)
print("Q(a0^2) =", Q.show().replace("x", "a0"))
print("All rational polynomial checks passed.")

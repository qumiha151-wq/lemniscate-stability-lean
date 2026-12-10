"""Certify coarse and sharp zero-turn bending-energy bounds using rationals only."""
from fractions import Fraction as F
from math import comb


def tangent_bound(n):
    r = F(5, 6)
    slope = F(0)
    intercept = F(0)
    for j in range(n + 1):
        c = F(comb(2 * j, j) ** 2, 16**j)
        slope += c * r**j
        intercept -= c * F(j, j + 1) * r ** (j + 1)
    assert 2 * intercept + slope > 0
    return 8 * F(157, 50) ** 2 * slope * (slope + 2 * intercept)


def normalized_sums(x, n):
    """K and 2E−K divided by pi/2, bounded by a decreasing-coefficient tail."""
    k = h = term = F(1)
    for j in range(1, n + 1):
        term *= x * F(2 * j - 1, 2 * j) ** 2
        k += term
        h -= term * F(2 * j + 1, 2 * j - 1)
    tail = term * x / (1 - x)
    return (k, k + tail), (h - tail * F(2 * n + 3, 2 * n + 1), h)


def arctan_bounds(x):
    """Adjacent partial sums of the alternating series for atan(x)."""
    lo = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(12))
    return lo, lo + x**25 / 25


assert tangent_bound(5) > F(1109160, 10000)
assert tangent_bound(9) > F(1120365, 10000)
m_lo, m_hi = F(826114765, 10**9), F(826114767, 10**9)
(k_lo, _), (h_lo, _) = normalized_sums(m_lo, 120)
(_, k_hi), (_, h_hi) = normalized_sums(m_hi, 120)
assert h_lo > 0 > h_hi
a_lo, a_hi = arctan_bounds(F(1, 5))
b_lo, b_hi = arctan_bounds(F(1, 239))
# Machin's identity gives pi = 16 atan(1/5) − 4 atan(1/239).
pi_lo, pi_hi = 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo
assert F(157, 50) < pi_lo
b8_lo = 8 * (2 * m_lo - 1) * (pi_lo * k_lo) ** 2
b8_hi = 8 * (2 * m_hi - 1) * (pi_hi * k_hi) ** 2
assert F(11243960, 100000) < b8_lo < b8_hi < F(11243962, 100000)
print("N=9 tangent lower bound > 112.0365")
print("0.826114765 < elliptic parameter < 0.826114767")
print("112.43960 < B8 < 112.43962")

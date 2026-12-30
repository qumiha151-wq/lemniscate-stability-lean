"""Rational bounds for the oscillator mean and the half-energy time."""
from fractions import Fraction as Q
from math import isqrt

N = 2048
step = 10**12


def sample(i):
    z = 1 - Q(i, N)**2
    w = 1 + z + z**2 + z**3
    r = isqrt(step**2 * w.denominator // w.numerator)
    lo, hi = Q(r, step), Q(r + 1, step)
    assert w * lo**2 <= 1 <= w * hi**2
    return z**2 * lo, z**2 * hi, lo, hi


def run():
    if not __debug__:
        raise RuntimeError("Use assertions for the integer checks")
    table = [sample(i) for i in range(N + 1)]
    # Numerator decreases, denominator increases.
    low = sum(p[0] for p in table[1:]) / sum(p[3] for p in table[1:])
    high = sum(p[1] for p in table[:-1]) / sum(p[2] for p in table[:-1])
    assert Q(456, 1000) < low <= high < Q(458, 1000)
    c = Q(4374, 3125) * Q(314, 100)**2 * Q(456, 1000)
    assert 15 / (4 * c) < Q(3, 5)
    print("0.456 < gamma < 0.458; 15/(4*C) < 0.60")


if __name__ == "__main__":
    run()

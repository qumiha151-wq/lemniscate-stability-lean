"""Exact rational arithmetic for Quartic.md. Only the standard library is used."""

from fractions import Fraction as F
from math import factorial


def w(n):
    n = abs(n)
    assert n >= 1
    return F((0, 45, 15, 23, 87, 266, 660, 1300)[n]) if n <= 7 else F(13, 20) * n**4


def v(n):
    n = abs(n)
    return (0, 1, 2, 4, 6, 25, 25, 12, 7, 6)[n] if n <= 9 else 4


def frequency_bound(t):
    finite = sum(
        F(v(t) + v(2*i-t), v(t)) / (w(i) + w(t-i))
        for i in range(-10, t+11) if i != 0 and i != t
    )
    tail = 2 * (1 + F(4, v(t))) / (3 * F(13, 20) * (10+t)**3)
    return F(3*t*t, 4) * (finite + tail)


def ceil_milli(q):
    return -((-1000*q.numerator)//q.denominator)


def main():
    for n in range(1, 8):
        assert w(n) >= F(3, 5)*n**4 - 150
    assert F(3, 40) - F(300, 24**4) >= F(1, 14)
    excess = sum(max(0, F(v(s), 4) - 1) for s in range(10))
    assert excess == F(57, 4)
    large = F(3, 4)*(F(28, 24) + F(4, 3)/F(13, 20)/24 + 2*14*excess/24**2)
    assert large < F("1.46")
    bounds = [frequency_bound(t) for t in range(1, 24)]
    assert max(bounds) < F("1.522")
    print("Frequency bounds, rounded up in thousandths")
    print([ceil_milli(b) for b in bounds])
    print("Maximizing frequency", bounds.index(max(bounds))+1)
    print("Maximum upper bound", max(bounds))

    q, a, b = F(".208"), F("2.393"), F(".113")
    assert sum((F("3.1415")/2)**j/factorial(j) for j in range(11)) > 1/q
    assert 12*q/(1+q*q) < a
    assert 12*q**3/(1-q*q) < b
    assert a+b < F("2.51")
    assert (a*a+(36*q**3)**2/(1-F(25, 9)*q**4))/2 < F("1.71")**2
    assert (F("3.1416")*F("1.71"))**2 < 2*F("3.80")**2
    assert F(3,40)*(2*F("3.80")+F(".325"))**2+F(3,2)*F("2.51")**2 < F("14.17")
    assert F("1.522")+F("14.17")/15 < F("2.467")
    assert F("2.467")*F(".325")**2 < F(".262")
    print("All checks passed")


if __name__ == "__main__":
    main()

"""Rational enclosures for the stationary value in EnergyWindow.zh.md."""
from fractions import Fraction as F

# Enclose sum |c_k| x^k and its derivative, k >= 1.
def positive(p, x):
    N = 880
    term = F(1)
    val, grad = F(0), F(0)
    for k in range(N):
        term *= abs((p - 2*k)*(p - 2*k - 1))*x/(4*(k+1)**2)
        val += term
        grad += (k+1)*term/x
    # Each coefficient is at most 1 in absolute value.
    tail = x**(N+1)/(1-x)
    tailprime = x**N*((N+1)-N*x)/(1-x)**2
    return val, val+tail, grad, grad+tailprime

def check():
    x0 = F("0.92790589099798631")
    x1 = F("0.92790589099798632")
    t0 = F("0.1367627831805034")
    t1 = F("0.1367627831805035")
    j0 = F("1.0852001106446299")
    j1 = F("1.0852001106446300")
    def eccentric(t):
        return ((1-t*t)/(1+t*t))**2
    assert 0 < x0 < x1 < 1 and 0 < t0 < t1 < 1
    assert eccentric(t1) < x0 and x1 < eccentric(t0)
    endpoints = []
    for x in (x0, x1):
        a, A, d, D = positive(F(1, 2), x)
        b, B, e, E = positive(F(3, 2), x)
        assert 0 < a < A < 1 and 0 < b < B and 0 < d < D and 0 < e < E
        # J = (1-a)(1+b).
        if x == x0:
            assert (1-A)*e > D*(1+B)
        else:
            assert (1-a)*E < d*(1+b)
        endpoints.append((a, A, b, B))
    left, right = endpoints
    assert j0 < (1-right[1])*(1+left[2])
    assert (1-left[0])*(1+right[3]) < j1
    print("Squared eccentricity parameter, axis ratio and energy bounds verified.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    check()

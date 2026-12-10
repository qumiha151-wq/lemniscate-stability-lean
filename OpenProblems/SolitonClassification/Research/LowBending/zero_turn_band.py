"""Enclose the closure inequality for the first tangent-angle harmonic using rational arithmetic."""
from fractions import Fraction as F
from math import factorial


def B0_lower(a,b):
    return sum((-1)**k*(a if k%2==0 else b)**(2*k) /
               (4**k*factorial(k)**2) for k in range(6))


def upper_tail(a,b):
    j3=b**3/48*(1-a**2/16+b**4/640)
    return 2*((j3/3)**2+2*(b**5/19200)**2)


def verify():
    # Exclude every amplitude in [0,11/5] at energy at most 36 pi.
    gap=None
    for i in range(2200):
        a,b=F(i,1000),F(i+1,1000)
        d=F(450,157)-a*a/2
        lhs=B0_lower(a,b)-d/8
        assert d>0 and lhs>0
        margin=lhs*lhs-d*upper_tail(a,b)
        assert margin>0,(a,b,margin)
        gap=margin if gap is None else min(gap,margin)
    return gap


if __name__=="__main__":
    print(verify())

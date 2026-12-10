"""Rational upper bound on the optimal energy of a nonsimple closed curve."""
from fractions import Fraction as F
from math import comb, factorial


def moment(n):
    # Mean of ((267/100) sin x - (2/5) sin^3 x)^(2n).
    return sum(comb(2*n,j)*F(267,100)**(2*n-j)*F(-2,5)**j*
               F(comb(2*(n+j),n+j),4**(n+j)) for j in range(2*n+1))


upper=sum((-1)**n*moment(n)/factorial(2*n) for n in range(7))
assert upper < -F(1,1000)
# pi < 22/7 gives 2*pi^2*((237/100)^2 +9/100) < 4*pi^2+74.
assert 2*F(22,7)**2*(F(237,100)**2+F(9,100)-2)<74
print(upper,float(upper))

"""Integer lower Darboux sums for the crossing angle of a low-bending figure eight."""
from fractions import Fraction as Q
from math import factorial, isqrt

N = 8192
S = 1 << 72
T = 1 << 36
PI_LO, PI_HI = Q(3141592, 10**6), Q(3141593, 10**6)


def ceil(x):
    return -((-x.numerator)//x.denominator)


def cos_bounds(j):
    # Evaluate two consecutive alternating cosine sums at j/N using integers.
    x2, y2 = j*j, N*N
    degree = 12
    denominator = factorial(2*degree)*N**(2*degree)
    numerator = 1
    denominator_power = 1
    for k in range(degree - 1, -1, -1):
        denominator_power *= y2
        numerator = numerator*x2 + (-1)**k*(factorial(2*degree)//factorial(2*k))*denominator_power
    upper = numerator
    lower = upper-j**(2*degree)
    return lower*S//denominator, -((-upper*S)//denominator)


def certify():
    # For the cheaper leaf E <= 9*pi and the full tangent-angle span is 2a.
    assert (2*Q(267,100))**2 > 9*PI_HI
    start=(N*PI_LO/2).__floor__()
    finish=ceil(N*Q(267,100))
    threshold=(N*(PI_LO-Q(3,4))).__floor__()
    upper_sigma=ceil(N*(PI_HI-Q(193,200)))
    cosines=[cos_bounds(j) for j in range(finish+1)]
    # A right endpoint in the u-variable gives a lower sum since cos decreases.
    lower_cos=[v[0] for v in cosines]
    lowest=[None,None]
    rows=[0,0]
    for j in range(start,finish):
        ca=cosines[j][1]
        den=-cosines[j+1][0]
        assert den>0
        weights=[isqrt(max(0,z-ca)) for z in lower_cos[1:j+1]]
        base=sum(weights)
        for side,action in enumerate((base,base+sum(weights[upper_sigma:]))):
            if side==0 and j<threshold:
                continue
            # 2*action/(N*T) is a lower bound on the weighted variation.
            assert S==T*T
            estimate=Q(4*action**2, N*N*den)
            assert estimate>9*PI_HI,(side,j,estimate)
            rows[side]+=1
            if lowest[side] is None or estimate<lowest[side][0]:
                lowest[side]=(estimate,j)
    for label,(b,j),count in zip(("beta <= 3/2","beta >= 193/100"),lowest,rows):
        print(label,"cells",count,"least_lower_floor_1e6",int(10**6*b),"at_cell",j)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions when replaying the certificate.")
    certify()

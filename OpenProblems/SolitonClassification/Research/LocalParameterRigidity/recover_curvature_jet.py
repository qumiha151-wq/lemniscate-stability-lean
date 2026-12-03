"""Recover marked positive-dilation supports from nine rational curvature derivatives."""
import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, factorial


def convolution(left, right, degree):
    return sum(left[j]*right[degree-j] for j in range(degree+1))


def forward(a, b, curvature, slope, normal, tangent):
    k, v, p, q = [[Fraction(x)] for x in (curvature, slope, normal, tangent)]
    k2 = []
    for n in range(8):
        k2.append(convolution(k, k, n))
        next_k = v[n]
        next_v = -convolution(k2, k, n)/2-a*p[n]-b*q[n]
        next_p = -convolution(k, q, n)
        next_q = int(n == 0)+convolution(k, p, n)
        for series, coef in zip((k, v, p, q), (next_k, next_v, next_p, next_q)):
            series.append(coef/(n+1))
    return tuple(coef*factorial(n) for n, coef in enumerate(k))


def rows(z):
    def derivative(shifts, n):
        if len(shifts) == 1:
            j = shifts[0]+n
            return z[j] if j < len(z) else Fraction(0)
        return sum(comb(n, r)*derivative(shifts[:1], r)*derivative(shifts[1:], n-r)
                   for r in range(n+1))

    indices = [0, 1, 2, 3, 4]
    if z[0] == z[1] == 0:
        indices.append(6)
    for n in indices:
        load = (derivative((0, 4), n)-derivative((1, 3), n)
                +Fraction(3, 2)*derivative((0, 0, 1, 1), n)
                +Fraction(5, 2)*derivative((0, 0, 0, 2), n)
                +Fraction(1, 2)*derivative((0,)*6, n))
        yield derivative((0, 0), n), z[n+1], load


def recover(values):
    z = tuple(Fraction(x) for x in values)
    if len(z) != 9:
        raise ValueError('Exactly nine signed derivatives k through k^(8) are required.')
    if not any(z[1:]):
        if z[0]:
            return dict(kind='circle', dilation=z[0]**4/2, rotation='arbitrary',
                        curvature=z[0], slope=0, normal=-1/z[0], tangent=0)
        return dict(kind='line', dilation='any positive value', rotation=0, curvature=0,
                    slope=0, normal=0, tangent='arbitrary at the marked point')
    if not any(z[:4]):
        raise ValueError('A nonconstant physical curvature cannot vanish to fourth order.')
    measurements = list(rows(z))
    for (x, y, load1), (u, v, load2) in combinations(measurements, 2):
        det = x*v-y*u
        if det:
            a = (load1*v-y*load2)/det
            b = (x*load2-load1*u)/det
            break
    else:
        raise ValueError('All admissible curvature measurement rows are dependent.')
    if a <= 0:
        raise ValueError('The recovered dilation is not positive.')
    force = z[2]+z[0]**3/2
    if z[0]:
        transverse = (z[3]+Fraction(3,2)*z[0]**2*z[1]+b)/z[0]
    else:
        order = next(i for i in (1, 2, 3) if z[i])
        transverse = z[order+3]/z[order]
    normal = (-a*force-b*transverse)/(a*a+b*b)
    tangent = (-b*force+a*transverse)/(a*a+b*b)
    if forward(a, b, z[0], z[1], normal, tangent) != z:
        raise ValueError('The reconstructed physical ODE does not reproduce the measured jet.')
    return dict(kind='nonconstant', dilation=a, rotation=b, curvature=z[0], slope=z[1],
                normal=normal, tangent=tangent)


def test():
    examples = [(25,0,1,1,Fraction(-1,10),Fraction(3,10)),
                (24,1,1,1,Fraction(-137,1154),Fraction(403,1154))]
    first, second = [forward(*initial) for initial in examples]
    assert first[:8] == second[:8] == (1,1,2,6,24,20,-80,-910)
    assert (first[8],second[8]) == (-7730,-7830)
    for s in [*examples, *product((1,2), (-1,0,1), (0,1,-1), (0,1), (0,1), (0,1))]:
        result = recover(forward(*s))
        if result['kind']=='nonconstant':
            assert tuple(result[key] for key in ('dilation','rotation','curvature','slope','normal','tangent'))==s
        else:
            assert result['kind']=='line' and s[1:5]==(0,0,0,0)
    assert recover([1,0,0,0,0,0,0,0,0])['kind']=='circle'
    for bad in ([0,0,0,0,0,0,0,0,1], [1,1,2,6,24,21,-80,-910,-7730]):
        try:
            recover(bad)
        except ValueError:
            continue
        raise AssertionError('Invalid jet unexpectedly accepted.')
    print('Exact round trips and rejection tests passed.')


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('jet',nargs='*',help='Nine integers or exact fractions, in derivative order.')
    ap.add_argument('--test',action='store_true')
    args=ap.parse_args()
    if args.test:
        test()
    else:
        try:
            print(json.dumps(recover(args.jet),default=str,indent=2))
        except ValueError as error:
            ap.error(str(error))

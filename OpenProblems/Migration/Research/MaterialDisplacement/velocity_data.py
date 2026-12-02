"""Exact Wiener norm bounds for the frozen material-coordinate Fourier curve."""
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


def convolution(a, b):
    # A Kronecker substitution with an offset accommodates signed coefficients.
    # Every product coefficient before offset removal fits in one base digit.
    oa = max(0, -min(a))
    ob = max(0, -min(b))
    capacity = min(len(a), len(b)) * (max(a) + oa) * (max(b) + ob)
    width = max(1, (max(capacity,max(a)+oa,max(b)+ob).bit_length() + 7) // 8)
    def pack(values, offset):
        return int.from_bytes(b''.join((v + offset).to_bytes(width, 'little') for v in values), 'little')
    n = len(a) + len(b) - 1
    digits = (pack(a, oa) * pack(b, ob)).to_bytes(n * width, 'little')
    def partial(values):
        sums = [0]
        for value in values:
            sums.append(sums[-1] + value)
        return sums
    suma, sumb = partial(a), partial(b)
    result = []
    for k in range(n):
        lo, hi = max(0, k+1-len(b)), min(k+1, len(a))
        blo, bhi = max(0, k+1-len(a)), min(k+1, len(b))
        raw = int.from_bytes(digits[k*width:(k+1)*width], 'little')
        result.append(raw - ob*(suma[hi]-suma[lo]) - oa*(sumb[bhi]-sumb[blo]) - (hi-lo)*oa*ob)
    return result


def modulus_ceiling(a, b):
    square = a*a+b*b
    root = isqrt(square)
    return root + (root*root < square)


def geometric_data(path):
    source = path.read_bytes()
    g = json.loads(source)
    m = g['modes']
    den = 2*g['den']
    (ax,bx),(ay,by) = g['coef']
    assert all(len(v)==m for v in (ax,bx,ay,by))
    # The coefficients represent d(X/scale)/du. Index m is Fourier mode 0.
    real = [a-b for a,b in zip(ax,by)][::-1]+[0]+[a+b for a,b in zip(ax,by)]
    imag = [a+b for a,b in zip(ay,bx)][::-1]+[0]+[a-b for a,b in zip(ay,bx)]
    freq = range(-m,m+1)
    qr = [-k*y for k,y in zip(freq,imag)]
    qi = [ k*x for k,x in zip(freq,real)]
    def conjugate_product(rr,ii):
        ac=convolution(real[::-1],rr)
        bd=convolution(imag[::-1],ii)
        ad=convolution(real[::-1],ii)
        bc=convolution(imag[::-1],rr)
        return [x+y for x,y in zip(ac,bd)],[x-y for x,y in zip(ad,bc)]
    dr,di = conjugate_product(real,imag)
    br,bi = conjugate_product(qr,qi)
    def real_imag(rr,ii):
        # Imaginary part of a spatial complex-valued function. Denominator 2.
        return [i+j for i,j in zip(ii,ii[::-1])],[j-i for i,j in zip(rr,rr[::-1])]
    br,bi=real_imag(br,bi)
    # Analytic weight (1+2^-15)^|n|, rounded up after each multiplication.
    unit=2**52
    weights=[unit]
    for _ in range(2*m):
        weights.append((weights[-1]*(2**15+1)+2**15-1)//2**15)
    def norms(rr,ii,denominator,orders):
        mid=len(rr)//2
        coefficients=[modulus_ceiling(x,y)*weights[abs(i-mid)] for i,(x,y) in enumerate(zip(rr,ii))]
        return [Fraction(sum(c*abs(i-mid)**j for i,c in enumerate(coefficients)),unit*denominator) for j in orders]
    p,q,r,s=norms(real,imag,den,range(4))
    dr[2*m]-=den**2
    defect,dc,de=norms(dr,di,den**2,range(3))
    bend,=norms(br,bi,2*den**2,[0])
    return dict(p=p,q=q,r=r,s=s,d=defect,c=dc/2,e=de/2,b=bend),g['scale'],sha256(source).hexdigest()


if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser()
    cli.add_argument('curve',type=Path)
    print({k:str(v) for k,v in geometric_data(cli.parse_args().curve)[0].items()})

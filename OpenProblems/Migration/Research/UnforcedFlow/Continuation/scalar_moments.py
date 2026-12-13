"""Certify the mean tangents of the short templates by integer moments.

If q is real, |exp(iq)-P_(n-1)(iq)| <= |q|^n/n!. For even n its
integral is a zero Fourier coefficient. No spatial sampling is used.
"""
from fractions import Fraction
from math import factorial
from pathlib import Path
from hashlib import sha256
import argparse
import json

here = Path(__file__).resolve().parent


def convolve(a,b):
    v = [0]*(len(a)+len(b)-1)
    w = v.copy()
    for j,(x,y) in enumerate(a):
        if x or y:
            for k,(c,d) in enumerate(b,j):
                v[k] += x*c-y*d
                w[k] += x*d+y*c
    return list(zip(v,w))


def moments(coeff,n):
    # Reality implies (q^(l+m))_0 is the coefficient inner product
    # of q^l and q^m. We only need the first n/2 vector powers.
    p = [(x,-y) for x,y in reversed(coeff)]+[(0,0)]+list(map(tuple,coeff))
    width = len(coeff)
    m = [1]
    u = [(1,0)]
    for j in range(n//2):
        v = convolve(p,u)
        odd = sum(x*c+y*d for (x,y),(c,d) in zip(u,v[width:-width]))
        even = sum(x*x+y*y for x,y in v)
        m.extend([odd,even])
        u = v
    return m


def prove(row,n):
    assert n >= 2 and n%2 == 0 and len(row) == 48
    m = moments(row,n)
    den = factorial(n) << (30*n)
    r,i = 0,0
    for j in range(n):
        c = m[j] * ((-1)**(j//2)) * (den//(factorial(j) << (30*j)))
        if j%2:
            i += c
        else:
            r += c
    error = m[n]
    assert error >= 0 and (abs(r)+abs(i)+error)*15 <= den
    return {"real":r,"imag":i,"error":error,"denominator":den}


def calculate(data,n):
    obj = json.loads(data)
    assert obj["template_constant"] == 0
    proof = [prove(row,n) for row in obj["templates"]]
    return {"angle_denominator":2**30,"order":n,"data_sha256":sha256(data).hexdigest(),
            "check":"15*(abs(real)+abs(imag)+error) <= denominator","rows":proof}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data",type=Path,default=here/"scalar_distance.json")
    p.add_argument("--out",type=Path)
    p.add_argument("--order",type=int,default=12)
    a = p.parse_args()
    result = calculate(a.data.read_bytes(),a.order)
    if a.out:
        a.out.write_bytes((json.dumps(result,separators=(",",":"),sort_keys=True)+"\n").encode())
    for j,r in enumerate(result["rows"]):
        print(j, float(Fraction(abs(r["real"])+abs(r["imag"])+r["error"],r["denominator"])),
              float(Fraction(r["error"],r["denominator"])))


if __name__ == "__main__":
    main()

"""Regenerate the two test weights. Only Lean's exact check is used in the proof."""
from math import cos, pi, fsum
import re
from pathlib import Path

src = (Path(__file__).resolve().parents[2] / 'LengthGrowth/Barrier/Coefficients.lean').read_text(encoding='utf8')
def coefficients(i):
    row = src.split(f'def c{i} :')[1].split(']')[0]
    return [int(s, 16) / 2**128 for s in re.findall(r'-?0x\w+', row)]

def value(x, row):
    a = b = 0.0
    for c in row[:0:-1]:
        a, b = 2*x*a-b+c, a
    return x*a-b+row[0]

k, p = coefficients(0), coefficients(1)
# Choose the affine weight by sampling the two approximate roots.
lo, hi = -1.0, 0.0
for _ in range(60):
    mid = (lo+hi)/2
    if value(mid, k) < 0:
        lo = mid
    else:
        hi = mid
start = 1 / value(-1, p)
slope = (1 / value(mid, p) - start) / (1+mid)
a = [slope + start, slope]
N = 512
angles = [pi*(i+0.5)/N for i in range(N)]
def ratio(x):
    return (1-value(x,a)*value(x,p)) / value(x,k)
f = [ratio(cos(t)) for t in angles]
b = [2*fsum(v*cos(j*t) for v,t in zip(f,angles))/N for j in range(92)]
b[0] /= 2
for row in (a,b):
    print([round(x * 2**22) for x in row])

"""Validate three zeros of the material label speed and enclose their positions."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import importlib.util
import json

def load_cover(path):
    spec=importlib.util.spec_from_file_location("normal_cover",path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)
def neg(a):return -a[1],-a[0]

def trig(interval,parity):
    theta=sum(interval)/2
    # Taylor's theorem on the real line, derivative bounded by one.
    total=sum((-1)**((i-parity)//2)*theta**i/factorial(i) for i in range(parity,121,2))
    err=abs(theta)**121/factorial(121)+(interval[1]-interval[0])/2
    return total-err,total+err

def check(tapes,cover):
    states,hashes=cover.load(tapes)
    rows=[]
    boxes=[(-3971,(-1,4),(-127,-122)),(-1508,(-528,-523),(41,46)),(2313,(553,558),(18,23))]
    for j,xbox,ybox in boxes:
        h=[]
        for i in [j,j+1]:
            k,u,p,q,b,theta=[tuple(Q(x,cover.DIGIT) for x in row) for row in states[i]]
            h.append(add(q,neg(mul(b,p))))
            if i==j:
                ct,st=trig(theta,0),trig(theta,1)
                x=add(mul(q,ct),neg(mul(p,st)))
                y=add(mul(q,st),mul(p,ct))
        assert h[0][1]<0<h[1][0]
        # Unit physical speed and adjacent labels less than 1/125 apart.
        for v,B in [(x,xbox),(y,ybox)]:
            assert Q(B[0],100)<v[0]-Q(1,125) and v[1]+Q(1,125)<Q(B[1],100)
        rows.append(dict(cell=j,x_hundredths=xbox,y_hundredths=ybox,
                         left_h_sign=-1,right_h_sign=1))
    return dict(tape_sha256=hashes,stationary_positions=rows)
if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("tapes",type=Path)
    parser.add_argument("--cover",type=Path,default=Path(__file__).resolve().parents[1]/"ForceLobes"/"normal_cover.py")
    parser.add_argument("--out",type=Path)
    p=parser.parse_args()
    result=check(p.tapes,load_cover(p.cover))
    if p.out:p.out.write_bytes((json.dumps(result,indent=2)+"\n").encode())
    print(result)


"""Enclose the angular derivative of the normal support at the Bernoulli crossing."""
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

def segment(a,b=None):
    return (Q(a),Q(a if b is None else b))

def plus(a,b):
    return (a[0]+b[0],a[1]+b[1])

def sub(a,b):
    return (a[0]-b[1],a[1]-b[0])

def times(a,b):
    s=[x*y for x in a for y in b]
    return (min(s),max(s))

def divide(a,b):
    assert b[1]<0 or b[0]>0
    return times(a,(1/b[1],1/b[0]))

def parse_matrix(source,name):
    row=next(x for x in source.splitlines() if x.startswith("def "+name+" :"))
    entries=[Q(x) for x in re.findall(r"\((-?\d+(?:/\d+)?)\)",row)]
    assert len(entries)==9
    return [entries[k:k+3] for k in (0,3,6)]

def box(source,name):
    row=next(x for x in source.splitlines() if x.startswith("def "+name+" :"))
    parts=re.findall(r"⟨(-?\d+),(\d+)⟩",row)
    assert len(parts)==6
    return [(Q(int(c)-int(r),10**28),Q(int(c)+int(r),10**28)) for c,r in parts]

def bounds(root):
    term=(root/"ZeroAngleTerminal.lean").read_text("utf8")
    mid=(root/"ZeroWide256.lean").read_text("utf8")
    J,E=parse_matrix(term,"refQ"),parse_matrix(term,"errQ")
    (a,b,c),(d,e,f),(g,h,i)=[[segment(x-y,x+y) for x,y in zip(js,es)] for js,es in zip(J,E)]
    # Column 3 of the inverse multiplied by det.
    n0=sub(times(b,f),times(c,e))
    n1=sub(times(c,d),times(a,f))
    n2=sub(times(a,e),times(b,d))
    det=plus(plus(times(g,n0),times(h,n1)),times(i,n2))
    u0,u1=divide(n0,det),divide(n1,det)
    # At node 278 the complete two variational columns have sup norm at most 3.
    D,K=box(mid,"d278"),box(mid,"k278")
    assert all(max(map(abs,v)) < 3 for v in D+K)
    # |s_0 - t_278| <= 2^-16 and |A|_op <= 17, also backwards in time.
    # exp(x) <= 1/(1-x) for 0<=x<1.
    x=Q(17,65536)
    shift=3*x/(1-x)
    v0,v1=plus(D[2],segment(-shift,shift)),plus(K[2],segment(-shift,shift))
    slope=plus(times(v0,u0),times(v1,u1))
    assert Q(1,5)<slope[0] and slope[1]<Q(5,4)
    return det,u0,u1,slope

if __name__=="__main__":
    src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2]/"SolitonClassification"
    for name,v in zip(["det","d'","k0'","normal support derivative"],bounds(src)):
        print(name, *[str(x) for x in v])

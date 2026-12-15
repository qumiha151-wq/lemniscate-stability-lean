"""Exact scalar comparison for the projected reference.
Tests the table arithmetic only. In particular, this does not certify
the angular residuals, the template bounds or any matrix witness.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from math import isqrt
from hashlib import sha256
import argparse, json

N=454
S=1<<160
def up(x):
    assert x>=0
    return Q(-((-x.numerator*S)//x.denominator),S)

def upper_root(x):
    assert x>=0
    n=isqrt((x.numerator*S*S)//x.denominator)
    q=Q(n+1,S)
    assert (q-Q(1,S))**2<=x<=q*q
    return q

# Each output line contains the numerators A, G, outgoing mean, q, w
# in that order, with common denominator 2^160. A is the one supplied
# residual allowance, and the other four are computed upper bounds.
def compute(elementary,lean):
    old=run_path(str(elementary/"check_tube.py"))
    flux=run_path(str(Path(__file__).with_name("flux_budget.py")))
    src,_,caps,_,roots,mesh,_=old["load"]()
    controls,loads,ts,knots=flux["tables"](lean)
    assert ts==mesh["time_scale"] and knots==mesh["knots"]
    guard=old["guard"]
    assert guard==Q(1000001,10**6)
    assert old["scale"]==S
    w=Q(0)
    m=up(Q(8*31,10**34))
    records=[]
    limits={}
    def add(name,x):
        assert isinstance(x,Q) and x>=0
        if name not in limits or x>limits[name][0]:
            limits[name]=(x,i)
    for i,E in enumerate(controls):
        k,side=divmod(i,2)
        c=caps["rows"][i]
        row=src["rows"][k]["sub"][side]
        R=roots["rows"][k]
        r=Q(R["root_num"],R["root_den"])
        h=Q(knots[k+1]-knots[k],2*ts)
        assert 4<=r<=300 and r==c["root"] and (4096*r).denominator==1
        A=up(guard*row["angular_rms"])
        assert A>0
        lo=8*(1+(min(E)-Q(1,100))/4)**4
        hi=8/(1-(max(E)+Q(1,100))/4)**4
        assert Q(15,2)<=lo<=hi<=15
        s=m
        m=up(m+hi*A)
        G=up(m/lo)
        assert s+hi*A<=lo*G and G<=Q(1,10**18)
        L=Q(loads[i],S)
        H=185*r**3
        payment=hi**3*(1+G)*(A+h*G*H)**2
        q=upper_root(payment)
        b=Q(1005,1000)*h*r**4
        assert 0<=b<=Q(1,4)
        previous=w
        w=up((2+b)*(q+w)/(2-b))
        assert (2+b)*(q+previous)<=(2-b)*w
        assert r**2*w<=Q(1,10**6)
        for name,x in (("cumulative",w*r*r),("mean",G),("row_growth",b),
                       ("squared_ratio",payment/L**2),
                       ("new_load",q),("angular",A),("correction",G*h*H)):
            add(name,x)
        assert q<=Q(5,4)*L and r<=263
        assert max(3*(y-x) for x,y in zip(E,E[1:]))+Q(1,50000)<=2*10**9*h
        fields=[A,G,m,q,w]
        assert all((x*S).denominator==1 for x in fields)
        records.append([int(x*S) for x in fields])
    assert len(records)==N
    digest=sha256(json.dumps(records,separators=(",",":")).encode()).hexdigest()
    def upper(x):
        d=10**42
        return "0."+str(-((-x.numerator*d)//x.denominator)).zfill(42) if x<1 else str(-((-x.numerator*10**8)//x.denominator))+"e-8"
    result=dict(rows=N,scale=S,sha256_rows=digest,order="forward",
                conditional=True,maximum_upper={k:[upper(x),i] for k,(x,i) in limits.items()})
    return records,result
def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    here=Path(__file__).resolve().parent
    root=here.parents[2]
    if here.parent.name!="UnforcedFlow":
        root=root/"outputs"/"open-problems"/"Migration"
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elementary",type=Path,default=root/"Research"/"UnforcedFlow"/"Elementary")
    parser.add_argument("--lean",type=Path,default=root/"Migration")
    parser.add_argument("--render",type=Path)
    args=parser.parse_args()
    records,result=compute(args.elementary,args.lean)
    lines=[("  ⟨"+", ".join(map(str,r))+"⟩") for r in reversed(records)]
    rows=",\n".join(lines)
    block="def tickets : List Ticket := [\n"+rows+"\n]"
    if args.render:
        args.render.write_bytes(block.encode("utf8"))
    elif (args.lean/"CubicData.lean").is_file():
        assert block in (args.lean/"CubicData.lean").read_text("utf8")
    print(json.dumps(result,indent=2))
if __name__=="__main__": main()

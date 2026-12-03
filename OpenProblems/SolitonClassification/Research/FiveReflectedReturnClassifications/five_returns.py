"""Validate transverse data and pitch response for five reflected physical profiles."""
from pathlib import Path
import json
import sys

here=Path(__file__).resolve().parent
for slug in ("TwoInflectionProfiles","two_inflection_profiles","BernoulliReturnClassification","bernoulli_return_classification"):
    sibling=here.parent/slug
    if sibling.is_dir():
        sys.path.insert(0,str(sibling))
import certify_return as interval
from certify import profiles,evolve,field
from flint import arb,arb_mat,ctx
from certify_return import exactbounds
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def target(n):
    p,q = (n,1) if isinstance(n,int) else n
    return arb.pi()*p/q

def residual(x,w,n):
    z,*_=evolve(x,w,256,27,True)
    ix=(1,3,4)
    return arb_mat([[z[j]-(target(n) if j==4 else 0)] for j in ix]),arb_mat([[z[5+j],z[10+j],field(z)[j]] for j in ix])

def refine(n,params):
    center=list(map(arb,params))
    for _ in range(2):
        F,J=residual(center,arb(0),n)
        dx=J.inv()*F
        center=[(x-dx[i,0]).mid() for i,x in enumerate(center)]
    r=arb(1)/2**68
    F,J0=residual(center,arb(0),n)
    _,J=residual(center,r,n)
    I=arb_mat([[int(i==j) for j in range(3)] for i in range(3)])
    C=arb_mat([[J0[i,j].mid() for j in range(3)] for i in range(3)]).inv()
    C=arb_mat([[C[i,j].mid() for j in range(3)] for i in range(3)])
    E=I-C*J
    lip=max(sum(abs(E[i,j]).upper() for j in range(3)).upper() for i in range(3))
    shift=max(abs(x[0]).upper() for x in (C*F).tolist())
    assert abs(C.det())>0 and shift+lip*r<r and lip<1
    assert all(abs(x-arb(y))+r<arb(1)/2**40 for x,y in zip(center,params))
    return center,r,lip,shift

def prove(n,params):
    center,r,lip,shift=refine(n,params)
    d,k,L=[x+arb(0,r) for x in center]
    steps=320;order=20;h=L/steps
    z=[k,arb(0),-d,arb(0)]+[arb(i==j) for j in range(4) for i in range(4)]+[arb(0)]*4
    radial_gaps=[]
    for _ in range(steps):
        box=interval.tube(z,h.upper())
        radial_gaps.append(max(abs(box[3]).lower(),abs(1+box[0]*box[2]).lower()))
        j=interval.jet(z,order-1);rem=interval.jet(box,order)
        z=[a(h)+h**order*b[order] for a,b in zip(j,rem)]
    assert min(radial_gaps)>0
    H=arb_mat([[z[4+4*j+i] for j in range(4)] for i in range(4)])
    rev=arb_mat([[(-1 if i%2 else 1) if i==j else 0 for j in range(4)] for i in range(4)])
    half=arb_mat([[v] for v in z[20:24]])
    V=rev*H.inv()
    M=V*rev*H
    b=V*(half+rev*half)
    f=interval.recurrence([k,arb(0),-d,arb(0)]+[arb(0)]*20,0,True)[:4]
    assert abs(f[3])>0
    A=arb_mat([[M[i,j]-f[i]/f[3]*M[3,j] for j in range(3)] for i in range(3)])
    B=arb_mat([[b[i,0]-f[i]/f[3]*b[3,0]] for i in range(3)])
    N=A-arb_mat([[int(i==j) for j in range(3)] for i in range(3)])
    D=arb_mat([[N[i,0],N[i,1],B[i,0]] for i in range(3)]).det()
    tr=sum(A[i,i] for i in range(3))
    print(n,'trace',tr.str(16),'drift minor',D.str(16),'min radial gap',min(radial_gaps).str(7),flush=True)
    assert abs(tr-1)>2 and abs(D)>0
    return dict(angle_index=n,center=[exactbounds(x) for x in center],radius_exponent=-68,cube_norm=exactbounds(lip),
        center_shift=exactbounds(shift),half_steps=steps,half_order=order,section_crossing=exactbounds(f[3]),
        Q_or_Qprime_lower=exactbounds(min(radial_gaps)),section_matrix=[[exactbounds(A[i,j]) for j in range(3)] for i in range(3)],
        pitch_column=[exactbounds(B[i,0]) for i in range(3)],trace=exactbounds(tr),drift_minor=exactbounds(D))

if __name__=="__main__":
    ctx.prec=224
    results=[prove(n,x) for n,x in profiles]
    from fractions import Fraction as Q
    table=[("-22.80","-22.79","79.05","79.06","0.22"),
        ("56.68","56.69","136.36","136.37","0.43"),
        ("-148.26","-148.25","-4.32","-4.31","0.27"),
        ("266.57","266.58","44.07","44.09","0.18"),
        ("-1.381","-1.380","2.788","2.789","1.06")]
    def bounds(e):
        return [Q(int(m))*Q(2)**p for m,p in e]
    for row,t in zip(results,table):
        a,b,c,d,g=map(Q,t)
        tl,tu=bounds(row["trace"])
        dl,du=bounds(row["drift_minor"])
        assert a<tl<=tu<b and c<dl<=du<d and g<bounds(row["Q_or_Qprime_lower"])[0]
    (here/"five_returns.json").write_bytes((json.dumps(results,indent=2)+"\n").encode())


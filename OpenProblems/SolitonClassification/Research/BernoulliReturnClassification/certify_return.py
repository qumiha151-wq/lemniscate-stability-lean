"""Outward-rounded full support return and pitch response at the Bernoulli orbit."""
from pathlib import Path
import json
import sys

here=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
try:
    from flint import arb, arb_mat, arb_poly, ctx, acb
except ImportError:
    sys.path.insert(0,str(here.parents[1]/"pydeps"))
    from flint import arb, arb_mat, arb_poly, ctx, acb

def exactbounds(x):
    def endpoint(y):
        mantissa,exponent=y.man_exp()
        return [str(mantissa),int(exponent)]
    return [endpoint(x.lower()),endpoint(x.upper())]

def recurrence(z,i,constant=False):
    k,v,p,q=z[:4]
    k2=k*k
    get=(lambda x:x) if constant else (lambda x:x[i])
    res=[get(v),-get(k2*k)/2-get(p),-get(k*q),int(i==0)+get(k*p)]
    for j in range(4,24,4):
        K,V,P,Q=z[j:j+4]
        forcing=get(q) if j==20 else 0
        res.extend([get(V),-3*get(k2*K)/2-get(P)-forcing,
            -get(K*q)-get(k*Q),get(K*p)+get(k*P)])
    return res

def tube(z,h):
    widths=[2*h*abs(v)+arb(1)/10000 for v in recurrence(z,0,True)]
    for _ in range(25):
        B=[x+arb(0,r.upper()) for x,r in zip(z,widths)]
        velocities=recurrence(B,0,True)
        needs=[(h*abs(v)).upper() for v in velocities]
        if all(a<b for a,b in zip(needs,widths)):
            return B
        widths=[max((a+h/10000).upper(),(2*b).upper()) for a,b in zip(widths,needs)]
    raise ArithmeticError("Picard tube")

def jet(z,n):
    p=[arb_poly([x]) for x in z]
    for i in range(n):
        for f,c in zip(p,recurrence(p,i)):
            f[i+1]=c/(i+1)
    return p

def compute(steps=256,order=19):
    ctx.prec=192
    d=(arb(15)/2).root(4)
    K=acb(-1).elliptic_k()
    assert K.imag.is_zero()
    T=4*d*K.real
    h=T/steps
    z=[3/d,arb(0),-d,arb(0)]+[arb(i==j) for j in range(4) for i in range(4)]+[arb(0)]*4
    for _ in range(steps):
        B=tube(z,h.upper())
        p=jet(z,order-1)
        r=jet(B,order)
        z=[a(h)+h**order*b[order] for a,b in zip(p,r)]
    F=recurrence(z[:4]+[arb(0)]*20,0,True)[:4]
    assert F[3]<0
    # Return to q=0 at the outer Bernoulli radius. Chart uses (k,v,p).
    A=arb_mat([[z[4+4*j+i]-F[i]/F[3]*z[4+4*j+3] for j in range(3)] for i in range(3)])
    B=arb_mat([[z[20+i]-F[i]/F[3]*z[23]] for i in range(3)])
    N=A-arb_mat([[int(i==j) for j in range(3)] for i in range(3)])
    D=arb_mat([[N[i,0],N[i,1],B[i,0]] for i in range(3)]).det()
    tr=sum(A[i,i] for i in range(3))
    assert arb("17.5416867536")<tr<arb("17.5416867537")
    assert arb("33.2397940955")<D<arb("33.2397940957")
    assert F[3]<-arb("1.99999")
    assert max(abs(z[i]-x).upper() for i,x in enumerate([3/d,0,-d,0]))<arb(1)/10**18
    print('A=',A,'B=',B,'trace=',tr,'det[k,v,b]=',D,flush=True)
    rec=dict(steps=steps,order=order,precision=ctx.prec,period=exactbounds(T),
        return_matrix=[[exactbounds(A[i,j]) for j in range(3)] for i in range(3)],
        pitch_derivative=[exactbounds(B[i,0]) for i in range(3)],trace=exactbounds(tr),
        pitch_transversality_minor=exactbounds(D))
    if __name__=="__main__":
        (here/"return.json").write_bytes((json.dumps(rec,indent=2)+"\n").encode())
    return rec

if __name__=="__main__":
    compute()


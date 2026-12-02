"""Enclose the entire initial vertical support of an exactly closed Fourier input.
The additive constant is zero in the original material Fourier coordinate."""
import sys,json,argparse
from pathlib import Path
from fractions import Fraction as Q
here=Path(__file__).resolve().parent
from math import isqrt
import numpy as np

def bounds(g,N):
    B=2**54;A=2**55;D=int(g['den']);S=int(g['scale']);m=int(g['modes'])
    ar,br=g['coef'][1];k=np.arange(1,m+1)
    qc=np.array([(-S*b*A)//(D*i) for i,b in enumerate(br,1)],dtype=object)
    qs=np.array([(S*a*A)//(D*i) for i,a in enumerate(ar,1)],dtype=object)
    # Enclose B*cos(2*pi*j/N) on the first quadrant by repeatedly bisecting
    # angles. Every bound is an integer square root, with outward rounding.
    # The trigonometric identities are exact, including sin(x)=cos(pi/2-x).
    assert N>=4 and N&(N-1)==0
    quarter=[(B,B),(0,0)]
    while 4*(len(quarter)-1)<N:
        old=len(quarter)-1;new=[]
        for j in range(2*old+1):
            if j%2==0:new.append(quarter[j//2]);continue
            if j<=old:lo,hi=quarter[j]
            else:
                v,u=quarter[2*old-j];lo,hi=-u,-v
            lower=B*(B+lo)//2;upper=B*(B+hi)//2;q=isqrt(upper)
            new.append((isqrt(lower),q+int(q*q<upper)))
        quarter=new
    L=N//4;c=[quarter[j][0] for j in range(L)];s=[quarter[L-j][0] for j in range(L)]
    rad=max(hi-lo for lo,hi in quarter)
    c=np.array(c,dtype=object);s=np.array(s,dtype=object)
    cs=np.r_[c,-s,-c,s];sn=np.r_[s,c,-s,-c]
    lower=None;upper=None
    for j in range(0,N,64):
        ix=(np.arange(j,min(j+64,N))[:,None]*k[None,:])%N
        yy=cs[ix]@qc+sn[ix]@qs
        lo=min(yy);hi=max(yy)
        lower=lo if lower is None else min(lower,lo);upper=hi if upper is None else max(upper,hi)
    err=Q(2*m*B+rad*(sum(abs(qc))+sum(abs(qs))),A*B)
    second=Q(S*sum(i*(abs(a)+abs(b)) for i,(a,b) in enumerate(zip(ar,br),1)),D)
    between=second*Q(22**2,2*7**2*N**2)
    mn=Q(lower,A*B);mx=Q(upper,A*B)
    def data(u):return dict(num=int(u.numerator),den=int(u.denominator),approx=float(u))
    return dict(material_constant='zero Fourier mean of original coordinate',nodes=N,coordinate_scale=S,
                numerical_curve=False,minimum=[data(mn-err-between),data(mn+err)],
                maximum=[data(mx-err),data(mx+err+between)],root_and_coefficient_error=data(err),
                between_nodes_error=data(between),absolute_second_derivative_upper=data(second))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');p.add_argument('--nodes',type=int,default=16384);a=p.parse_args()
    result=bounds(json.loads((here/(a.src+'.curve.json')).read_text()),a.nodes)
    (here/(a.out+'.json')).write_text(json.dumps(result,indent=2))
    print([(v['approx']) for v in result['maximum']],[(v['approx']) for v in result['minimum']],flush=True)


"""Independent polynomial multiplication for a selected physical certificate slab.

FLINT multiplies ordinary polynomials with Gaussian-integer coefficients.
Time and space orders are embedded by Kronecker substitution with explicit shifts.
No digit extraction, balanced coding, or cyclic integer reduction is used.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from flint import fmpz_poly


def rounded_fields(ar,ai,order,root,scale,F):
    p,q=root
    result={}
    for j,k in zip(*np.nonzero((ar!=0)|(ai!=0))):
        j,k=int(j),int(k)
        v=(int(ar[j,k]),int(ai[j,k]))
        h=order%4
        a,b=[v,(-v[1],v[0]),(-v[0],-v[1]),(v[1],-v[0])][h]
        den=(1 if j==0 else 2)*scale*p**order
        factor=F*(q*k)**order
        a=(2*a*factor+den)//(2*den)
        b=(2*b*factor+den)//(2*den)
        if a==b==0:
            continue
        for n in {j,-j}:
            result[n,k]=(a,b)
            if k:
                result[n,-k]=(a,-b)
    return result


class Polynomial:
    def __init__(self,origin,r,i):
        self.origin,self.r,self.i=origin,r,i

    def __mul__(self,other):
        a,b=self.r,self.i
        c,d=other.r,other.i
        return Polynomial(self.origin+other.origin,a*c-b*d,a*d+b*c)

    def scale(self,n):
        return Polynomial(self.origin,self.r*n,self.i*n)

    def __add__(self,other):
        off=min(self.origin,other.origin)
        x,y=self.origin-off,other.origin-off
        return Polynomial(off,self.r.left_shift(x)+other.r.left_shift(y),
            self.i.left_shift(x)+other.i.left_shift(y))

    def norm(self):
        return int(sum(abs(x) for x in self.r)+sum(abs(x) for x in self.i))


def native(raw,stride):
    terms={j*stride+k:z for (j,k),z in raw.items()}
    if not terms:
        return Polynomial(0,fmpz_poly([]),fmpz_poly([]))
    lo,hi=min(terms),max(terms)
    r,i=[0]*(hi-lo+1),[0]*(hi-lo+1)
    for at,(a,b) in terms.items():
        r[at-lo],i[at-lo]=a,b
    return Polynomial(lo,fmpz_poly(r),fmpz_poly(i))


def sliced_sums(fields,F):
    """Multiply one temporal Fourier mode at a time, keeping spatial
    coefficients as univariate polynomials. Time symmetry halves the output."""
    null=Polynomial(0,fmpz_poly([]),fmpz_poly([]))
    one=native({(0,0):(1,0)},1)
    def slices(raw):
        buckets={}
        for (j,k),coeff in raw.items():
            if j>=0:
                buckets.setdefault(j,{})[0,k]=coeff
                if j:
                    assert raw[-j,k]==coeff
        degree=max(buckets,default=0)
        return [native(buckets.get(j,{}),1) for j in range(degree+1)]
    v,w,j,c,b,a,dc,db,da=map(slices,fields)
    def at(P,n):
        return P[abs(n)] if abs(n)<len(P) else null
    def coef(P,Q,n):
        lo=max(1-len(P),n-len(Q)+1)
        hi=min(len(P)-1,n+len(Q)-1)
        value=null
        for k in range(lo,hi+1):
            if P is Q and k>n-k:
                break
            term=at(P,k)*at(Q,n-k)
            value=value+(term.scale(2) if P is Q and k<n-k else term)
        return value
    v2=[coef(v,v,n) for n in range(2*len(v)-1)]
    max_time=max(4*max(len(z)-1 for z in (v,w,j)),2*max(len(z)-1 for z in (c,b,a,dc,db,da)))
    result=[0,0,0]
    for n in range(max_time+1):
        const=one if n==0 else null
        s0=const.scale(39*F**4)+coef(w,w,n).scale(120*F**2)+coef(v,j,n).scale(140*F**2)+(
            coef(v2,v2,n)).scale(50)+at(dc,n).scale(40*F**3)+coef(b,b,n).scale(-40*F**2)
        s1=const.scale(-F**4)+at(v2,n).scale(-100*F**2)+at(da,n).scale(40*F**3)+(
            at(b,n)).scale(80*F**3)+coef(a,a,n).scale(-40*F**2)
        s2=at(db,n).scale(40*F**3)+at(c,n).scale(40*F**3)+coef(b,a,n).scale(-40*F**2)
        for k,z in enumerate((s0,s1,s2)):
            result[k]+=(1 if n==0 else 2)*z.norm()
    return result


def check(base,records,n,sliced):
    rec=next(t for t in records if t['index']==n)
    with np.load(base/'cheb_adapt.npz') as a, np.load(base/'riccati_path_witnesses'/('s%03d.npz'%n)) as w:
        ar,ai=a['r'+str(n)],a['i'+str(n)]
        wr,wi=w['R'],w['I']
    p=json.loads((base/'riccati_path.json').read_bytes())['rows'][n]
    F=2**rec['bits']
    root=[p['root_num'],p['root_den']]
    assert rec['root']==root
    denominator=json.loads((base/'cheb_adapt.json').read_bytes())['spatial_scale']
    fields=[rounded_fields(ar,ai,l,root,denominator,F) for l in [1,2,3]]
    fields.extend(rounded_fields(wr[:,h],wi[:,h],l,root,p['witness_den'],F) for l in [0,1] for h in range(3))
    order=lambda fs:max(abs(k) for f in fs for (_,k) in f)
    K=max(4*order(fields[:3]),2*order(fields[3:]))
    assert K==rec['spatial_degree']
    if sliced:
        assert sliced_sums(fields,F)==rec['coefficient_sums']
        print(n,'all three exact coefficient sums match, sliced ordinary polynomials',flush=True)
        return
    v,w,j,c,b,a,dc,db,da=[native(f,2*K+1) for f in fields]
    const=native({(0,0):(1,0)},2*K+1)
    v2=v*v
    s0=const.scale(39*F**4)+(w*w).scale(120*F**2)+(v*j).scale(140*F**2)+(
        v2*v2).scale(50)+dc.scale(40*F**3)+(b*b).scale(-40*F**2)
    s1=const.scale(-F**4)+v2.scale(-100*F**2)+da.scale(40*F**3)+b.scale(80*F**3)+(a*a).scale(-40*F**2)
    s2=db.scale(40*F**3)+c.scale(40*F**3)+(b*a).scale(-40*F**2)
    assert [s.norm() for s in (s0,s1,s2)]==rec['coefficient_sums']
    print(n,'all three exact coefficient sums match, ordinary polynomials',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,required=True)
    p.add_argument('--records',type=Path,required=True)
    p.add_argument('--sliced',action='store_true')
    p.add_argument('slabs',nargs='+',type=int)
    args=p.parse_args()
    rows=json.loads(args.records.read_bytes())
    for i in args.slabs:
        check(args.inputs,rows,i,args.sliced)

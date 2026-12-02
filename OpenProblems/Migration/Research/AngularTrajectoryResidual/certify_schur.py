"""Whole-slab, all-Fourier-mode block column bounds for the linearization at a dyadic Chebyshev path."""
from trajectory import np,here,argparse,json
from fractions import Fraction as Q
from math import isqrt
from hashlib import sha256
from flint import fmpz_poly
S=2**36
def updiv(a,b):return (a+b-1)//b
def upper_abs(x,y):
    r=x*x+y*y;q=isqrt(r);return q+(q*q<r)
def conv(a,b):
    v=(fmpz_poly(a)*fmpz_poly(b)).coeffs()
    return [int(t) for t in v]+[0]*(len(a)+len(b)-1-len(v))
def prod(a,b):return [updiv(v,S) for v in conv(a,b)]
def add(a,b):
    if len(b)>len(a):return add(b,a)
    sh=(len(a)-len(b))//2;c=a.copy()
    for i,v in enumerate(b):c[sh+i]+=v
    return c
def symmetric(part):return part[:0:-1]+part
def caps(r,im,D):
    m=r.shape[1]-1
    c=[updiv(S*sum(upper_abs(int(x),int(y)) for x,y in zip(r[:,j],im[:,j])),D) for j in range(m+1)]
    v=symmetric([j*c[j] for j in range(m+1)]);w=symmetric([j*j*c[j] for j in range(m+1)])
    v2=prod(v,v);v3=prod(v2,v);v4=prod(v2,v2)
    mix=add(prod(w,w),[updiv(z,2) for z in v4])
    A=add([updiv(z,abs(j-4*m)) if j!=4*m else 0 for j,z in enumerate(mix)],[5*z for z in prod(v,w)])
    B=[updiv(5*z,2) for z in v2];return v,w,v3,A,B
def den_columns(g,J):
    m=(len(g)-1)//2
    inv=[updiv(S,abs(i)) if i else 0 for i in range(-m,J+m+1)]
    return conv(g,inv)[2*m:2*m+J+1]
def interval_cumulative(g,K,J):
    m=(len(g)-1)//2;pref=[0]
    for v in g:pref.append(pref[-1]+v)
    def one(j):
        start=max(0,m+j-K);end=min(len(g),m+j+K+1)
        return pref[end]-pref[start] if start<end else 0
    return [one(j) for j in range(J+1)]
def at(poly,j):
    ix=(len(poly)-1)//2+j
    return poly[ix] if 0<=ix<len(poly) else 0
def graph(g,j,h):
    return Q(g,S**3)*min(h,Q(1,j**4)) if j else Q(0)
def ceilout(x):return updiv(x.numerator*10**12,x.denominator)
def certify(r,im,D,h):
    v,w,v3,A,B=caps(r,im,D);m=(len(v)-1)//2;J=max(8*m+64,8192)
    At,Bt,V=sum(A),sum(B),sum(v);dw=den_columns(w,J);d3=den_columns(v3,J)
    full=[j*(At*S*S+2*V*d3[j])+j*j*(Bt*S*S+2*V*dw[j]) for j in range(J+1)]
    def far(j):
        return (Q(At,S)+2*Q(V,S)*Q(sum(v3),S)/(j-3*m))/j**3+(Q(Bt,S)+2*Q(V,S)*Q(sum(w),S)/(j-m))/j**2
    beyond=far(J+1)
    # The unrounded analytical all-column majorant decreases for j>3m.
    while beyond>=Q(1,2):
        J*=2;dw=den_columns(w,J);d3=den_columns(v3,J)
        full=[j*(At*S*S+2*V*d3[j])+j*j*(Bt*S*S+2*V*dw[j]) for j in range(J+1)]
        beyond=far(J+1)
    idx=[j for j in range(1,J+1) if (2*full[j]*h.numerator>=S**3*h.denominator and 2*full[j]>=S**3*j**4)]
    K=max(8,max(idx,default=0))
    # Sum each individual convolution envelope into the low output band before dividing by the input graph weight.
    aL=interval_cumulative(A,K,J);bL=interval_cumulative(B,K,J)
    vL=interval_cumulative(v,K,K+m);fpos=[vL[j]*updiv(S,j) if j else 0 for j in range(K+m+1)]
    f=symmetric(fpos);mw=conv(f,w);m3=conv(f,v3)
    low=[j*(aL[j]*S*S+2*at(m3,j))+j*j*(bL[j]*S*S+2*at(mw,j)) for j in range(J+1)]
    assert all(0<=x<=y for x,y in zip(low,full))
    ll=lh=hl=hh=Q(0);allq=beyond
    for j,(aa,ff) in enumerate(zip(low,full)):
        q=graph(aa,j,h);rest=graph(ff-aa,j,h);allq=max(allq,q+rest)
        if j<=K:ll=max(ll,q);hl=max(hl,rest)
        else:lh=max(lh,q);hh=max(hh,rest)
    # Only output indices |k-j|<=4m can occur; if the low block does not end before J,
    # using the total tail bound for both blocks remains valid.
    hh=max(hh,beyond)
    if J+1<=K+4*m:lh=max(lh,beyond)
    assert hh<Q(1,2)
    return dict(K=K,J=J,full=ceilout(allq),low_from_low=ceilout(ll),low_from_high=ceilout(lh),
                high_from_low=ceilout(hl),high_from_high=ceilout(hh),far_upper=ceilout(beyond),
                low_feedback=ceilout(lh*hl/(1-hh)))
def run(tag,out,start,stop):
    meta_path=here/(tag+'.json');path=here/(tag+'.npz');meta=json.loads(meta_path.read_bytes());ref=np.load(path);times=meta['knots'];end=min(stop,meta['slices'])
    info=dict(input_sha256=sha256(path.read_bytes()).hexdigest(),metadata_sha256=sha256(meta_path.read_bytes()).hexdigest(),start=start,stop=end,
        bound_scale=10**12,caps_scale=S,rows=[],entire_nonlinear_error_tube=False)
    dest=here/(out+'.json')
    if dest.exists():
        old=json.loads(dest.read_bytes());assert all(old[k]==info[k] for k in ('input_sha256','metadata_sha256','start','stop'))
        info=old
    for i in range(start+len(info['rows']),end):
        h=Q(times[i+1]-times[i],meta['time_scale']);r=certify(ref['r'+str(i)],ref['i'+str(i)],meta['spatial_scale'],h);r['i']=i
        info['rows'].append(r);info['complete']=i+1==end
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(info,indent=2));tmp.replace(dest)
        print(i,r['K'],r['high_from_high']/1e12,r['low_feedback']/1e12,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('out');p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=10**5)
    a=p.parse_args();run(a.tag,a.out,a.start,a.stop)


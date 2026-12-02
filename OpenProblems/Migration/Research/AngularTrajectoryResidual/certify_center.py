"""Bound the full continuous vertical-center residual with analytic quadrature tails."""
from fft_residual import *
from math import factorial,log2
from fractions import Fraction as F
def absolute_row_sums(R,I,D,orders):
    rows=[];m=R.shape[1]-1
    for a,b in zip(R,I):
        t=[]
        for power in orders:
            sn=sum((1 if k==0 else 2)*(abs(int(x))+abs(int(y)))*k**power for k,(x,y) in enumerate(zip(a,b)))
            t.append(arb(sn)/D)
        rows.append(t)
    return rows
def selection(R,I,D,sc,h):
    p,m=np.array(R.shape)-1;p,m=int(p),int(m);caps=absolute_row_sums(R,I,D,[0,1,2]);H=arb(h.numerator)/h.denominator
    c=(abs(R.astype(float))+abs(I.astype(float))).sum(axis=0)*GUARD/D+TINY
    k=np.arange(m+1,dtype=float);best=None
    def arb_upper(z):return int(z.upper().ceil().unique_fmpz())
    # Global complex-time radius only. Spatial x remains real for the time quadrature theorem.
    for num in (2,3,4,5,6,7,8,9,10,12):
        eta=arb(num)/10;co=[(l*eta).cosh() for l in range(p+1)]
        si=[(l*eta).sinh() for l in range(p+1)]
        imag=sum(z[0]*b for z,b in zip(caps,si));V,W=[sum(z[j]*b for z,b in zip(caps,co)) for j in (1,2)]
        esc=sum(abs(arb(float(s)))*t for s,t in zip(sc[:,0],co)).exp()
        deriv=2*sum(l*l*t*abs(arb(float(z))) for l,(t,z) in enumerate(zip(co,sc[:,1])))
        M=deriv+8*H*esc*(V*W+W*W+V**4/2)*imag.exp()
        q=max(12,arb_upper(((4*M*M/(1-(-eta).exp())).log()+arb(56)*arb(10).log())/(2*eta)))
        if best is None or q<best[0]:best=q,eta
    q,eta=best
    # On the real times, trigonometric analyticity at |Im x|<=sigma controls
    # aliasing of the spatial mean of U sin(theta). Upper coefficient sums
    # for the real part and the imaginary part are evaluated by Arb.
    cold=[sum(abs(int(x))+abs(int(y)) for x,y in zip(R[:,j],I[:,j]))*(2 if j else 1) for j in range(m+1)]
    ell=sum(abs(arb(float(x))) for x in sc[:,0])
    nn=None
    for scale in (2,4,6,8,10,12,15,18,21,24):
        sigma=arb(scale)/max(1,m)
        rr=sigma.exp();rrneg=(-sigma).exp();w=arb(1);wi=arb(1);im=arb(0);V=arb(0);W=arb(0)
        for j,a in enumerate(cold):
            z=arb(a)/D;im+=z*(w-wi)/2;V+=j*z*w;W+=j*j*z*w;w*=rr;wi*=rrneg
        mg=8*H*ell.exp()*(V*W+W*W+V**4/2)*im.exp()
        need=max(8*m+1,arb_upper((arb(4).log()+mg.log()+arb(25)*arb(10).log())/sigma),256)
        tile=1<<(need-1).bit_length()
        if nn is None or tile<nn:nn=tile
    assert nn<=131072
    return q,nn
@lru_cache(None)
def nodes(q,p):
    ret=[]
    for j in range(q):
        x,w=arb.legendre_p_root(q,j,True);A=[arb(1),x];B=[arb(0),arb(1)]
        for l in range(2,p+1):A.append(2*x*A[-1]-A[-2]);B.append(2*A[-2]+2*x*B[-1]-B[-2])
        def vc(row):
            v=np.array([float(t.mid()) for t in row]);return v,np.array([up(float(abs(a-arb(float(b))).upper())) for a,b in zip(row,v)])
        ret.append((vc(A),A,B,up(float((w/2).upper()))))
    return ret
def real_sin(x):
    halfpi=float(np.pi/2);assert abs(arb.pi()/2-arb(halfpi))<arb(2)**-51
    j=np.rint(x/halfpi).astype(np.int64);t=x-j*halfpi
    assert np.max(abs(t))<.80 and np.max(abs(j))<10**6
    z=t*t;even=0.;odd=0.
    for n in range(9,-1,-1):
        even=(-1)**n/factorial(2*n)+z*even;odd=(-1)**n/factorial(2*n+1)+z*odd
    s=np.choose(j%4,[t*odd,even,-t*odd,-even])
    error=up(2e-13+16*U*(1+maxs(x)+float(np.max(abs(j)))*2))
    return s,error
def slab(R,I,D,sc,frac):
    ctx.prec=128;q,n=selection(R,I,D,sc,frac);p,m=np.array(R.shape)-1
    coeff=(R+1j*I)/D;cap=GUARD*(abs(coeff.real)+abs(coeff.imag))+TINY
    knots=np.arange(m+1,dtype=float);ks=np.fft.fftfreq(n)*n
    inv=np.zeros(n,complex);inv[ks!=0]=1/(1j*ks[ks!=0]);H=arb(frac.numerator)/frac.denominator
    square=0.;error_sq=0.
    for wt,A,B,wgt in nodes(q,p):
        z,err=combo(coeff,cap,wt);v=physical(*indexcap(z,err,1j*knots,n));w=physical(*indexcap(z,err,-knots**2,n))
        th=physical(*indexcap(z,err,knots*0+1,n))
        v2=product(v,v);M=add(product(w,w),scale(product(v2,v2),-.5));Y,YE=back(*M)
        anti=physical(Y*inv,up(YE+8*U*l2(Y)));u=add(anti,scale(product(v,w),-1))
        si,se=real_sin(th[0].real);sn=(si,up(se+th[1]));f,fe=product(u,sn)
        approx=f.real.mean();meanerr=up(fe+4*n*U*maxs(f)+TINY)
        e=sum(arb(float(s))*t for s,t in zip(sc[:,0],A)).exp();deriv=2*sum(arb(float(s))*t for s,t in zip(sc[:,1],B))
        g=deriv-8*H*e*arb(float(approx));value=float(g.mid());ge=up(float((abs(g-arb(value))+8*H*e*arb(meanerr)).upper())+1e-25)
        square+=wgt*value*value;error_sq+=wgt*ge*ge
    # For G^2 the analytic Chebyshev quadrature tail was bounded by 1e-56.
    rb=up(sqrt(square)+sqrt(error_sq)+1e-28)
    return dict(center=qceil(rb),nodes=q,spatial=n,roundoff=qceil(up(sqrt(error_sq))))
def run_center(src,out,lo,hi):
    meta=json.loads((here/(src+'.json')).read_bytes());path=here/(src+'.npz');raw=np.load(path);ticks=meta['knots'];dest=here/(out+'.json');nn=min(hi,meta['slices'])
    if dest.is_file():ans=json.loads(dest.read_bytes())
    else:ans=dict(reference_sha256=sha256(path.read_bytes()).hexdigest(),start=lo,stop=nn,rows=[],scale=10**25,complete=False)
    for i in range(lo+len(ans['rows']),nn):
        h=F(ticks[i+1]-ticks[i],meta['time_scale'])
        b=slab(raw['r'+str(i)],raw['i'+str(i)],meta['spatial_scale'],raw['s'+str(i)],h)
        ans['rows'].append(dict(i=i,**b));ans['total']=sum(v['center'] for v in ans['rows']);ans['complete']=i+1==nn
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(ans,indent=2));tmp.replace(dest)
        print(i,b['nodes'],b['spatial'],b['center']/1e25,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=100000)
    a=p.parse_args();run_center(a.src,a.out,a.start,a.stop)


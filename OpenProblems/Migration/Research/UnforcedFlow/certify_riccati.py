"""Continuum space-time verification of normalized periodic Riccati square completions."""
from fft_residual import here,np,json,argparse,up,GUARD,U,TINY,FFTERR,tables,arb,ctx
from math import sqrt,ceil,pi
from fractions import Fraction as Q
from functools import lru_cache

def truncate(C,fac,tol):
    cap=2*GUARD*(abs(C.real)+abs(C.imag));big=(cap*abs(fac)[None,:])*GUARD
    t=np.r_[np.cumsum(big.sum(axis=1)[::-1])[::-1],0]*GUARD
    d=max(0,int(np.where(t<tol)[0][0])-1)
    k=np.r_[np.cumsum(big.sum(axis=0)[::-1])[::-1],0]*GUARD
    m=max(0,int(np.where(k<tol)[0][0])-1)
    err=up(t[d+1]+k[m+1]);total=up(big.sum())
    return C[:d+1,:m+1],fac[:m+1],d,m,err,total
@lru_cache(None)
def temporal(N,d,j):
    ctx.prec=120;u=(arb(j)/N).cos_pi();T=[arb(1)]
    if d:T.append(u)
    for l in range(2,d+1):T.append(2*u*T[-1]-T[-2])
    c=np.array([float(x.mid()) for x in T])
    err=np.array([up(float(abs(x-arb(float(v))).upper())) for x,v in zip(T,c)])
    return c,err
def transform_rows(a):
    n=a.shape[1];rev,roots=tables(n);z=a[:,rev].copy(order='C');B=len(z)
    for row in roots:
        m=len(row);c=z.reshape(B,-1,2*m);even=c[:,:,:m].copy();odd=c[:,:,m:]*row
        c[:,:,:m]=even+odd;c[:,:,m:]=even-odd
    return z.real
def error_budget(norm,err):
    def mul(a,b):
        return up(a[0]*b[0]),up(a[0]*b[1]+b[0]*a[1]+a[1]*b[1]+16*U*(a[0]+a[1])*(b[0]+b[1]))
    def add(a,b):
        return up(a[0]+b[0]),up(a[1]+b[1]+16*U*(a[0]+b[0]+a[1]+b[1]))
    def times(a,val):return mul(a,(val,0))
    v,w,j,c,b,a,dc,db,da=zip(norm,err)
    v2=mul(v,v);vv=mul(v2,v2)
    m0=add(add(add((1.,0.),times(mul(w,w),3)),times(mul(v,j),3.5)),add(times(vv,1.25),add(dc,mul(b,b))))
    m1=add(times(v2,2.5),add(da,add(times(b,2),mul(a,a))))
    cross=add(db,add(c,mul(b,a)))
    return up(max(add(m0,cross)[1],add(m1,cross)[1])+1e-13)
def check(A,W,root,dense=1):
    kk=np.arange(A.shape[1],dtype=float)/root;k=np.arange(W.shape[2],dtype=float)/root;unit=k*0+1
    # A truncated polynomial is certified by Bernstein on the grids. The full
    # input differs from it by globally bounded omitted Fourier/Chebyshev tails.
    fields=[truncate(A,(1j*kk)**j,2.e-7) for j in (1,2,3)]+[truncate(W[:,i],unit,2.e-7) for i in range(3)]+[truncate(W[:,i],1j*k,2.e-7) for i in range(3)]
    errs=[f[4] for f in fields];norm=[f[5] for f in fields];rest=error_budget(norm,errs)
    dx=max(4*max(f[3] for f in fields[:3]),2*max(f[3] for f in fields[3:]))
    dt=max(4*max(f[2] for f in fields[:3]),2*max(f[2] for f in fields[3:]))
    nx=1<<(max(256,4*dx*dense)-1).bit_length();nt=max(16,2*dt*dense)
    assert nx<=131072 and dx*4<=nx and dt*2<=nt
    worst=0.
    for z in range(nt+1):
        base=np.zeros((9,nx),complex);numerr=[]
        for r,(C,fa,d,m,_,_) in enumerate(fields):
            wt,ew=temporal(nt,d,z)
            c=np.sum(wt[:,None]*C,axis=0)
            cap=(abs(C.real)+abs(C.imag))*GUARD+TINY
            ce=np.sum((ew+32*(d+1)*U*(abs(wt)+ew))[:,None]*cap,axis=0)
            s=c*fa;base[r,:m+1]=s
            if m:base[r,-m:]=s[1:][::-1].conjugate()
            # Last term includes the elementary roundoff of the normalized spectral multipliers.
            er=2*np.sum(abs(fa)*(ce+32*U*(abs(c.real)+abs(c.imag))))+sqrt(2*nx)*FFTERR*sqrt(float(np.sum(s.real*s.real+s.imag*s.imag)))
            numerr.append(up(er))
        v,w,j,c,b,a,dc,db,da=transform_rows(base)
        h0=(1.-.025)+3*w*w+3.5*v*j+1.25*(v*v)**2+dc-b*b;h1=-.025-2.5*v*v+da+2*b-a*a
        cross=db+c-b*a
        mx=float(np.max(np.maximum(abs(h0),abs(h1))+abs(cross)))
        worst=max(worst,up(mx+error_budget(norm,numerr)))
    # pi^2<10. The spatial nearest-point distance is pi/nx, the temporal
    # one is pi/(2*nt) after extending the time polynomial evenly and periodically.
    beta_x=1-5*(dx/nx)**2;beta_t=1-1.25*(dt/nt)**2
    allowance=up(worst/(beta_x*beta_t)+rest)
    return allowance,dict(spatial_degree=dx,temporal_degree=dt,nx=nx,nt=nt,grid_max=worst,tail=rest)
def run(src,proposed,out,lo,hi):
    meta=json.loads((here/(src+'.json')).read_bytes());raw=np.load(here/(src+'.npz'));D=meta['spatial_scale'];ts=meta['knots'];T=meta['time_scale']
    schedule=json.loads((here/(proposed+'.json')).read_bytes());end=min(hi,len(schedule['rows']));directory=here/(proposed+'_witnesses')
    dest=here/(out+'.json')
    if dest.is_file():rows=json.loads(dest.read_bytes())['rows']
    else:rows=[]
    for i in range(lo+len(rows),end):
        rec=schedule['rows'][i];r=Q(rec['root_num'],rec['root_den']);root=float(r);a=(raw['r'+str(i)]+1j*raw['i'+str(i)])/D
        f=np.load(directory/('s%03d.npz'%i));W=(f['R']+1j*f['I'])/rec['witness_den']
        for dense in (1,2):
            err,details=check(a,W,root,dense)
            if err<.025:break
        assert err<.025,('square-completion margin exhausted',i,err)
        num=ceil(up(err)*10**12);assert num*40<10**12
        rows.append(dict(i=i,root_num=r.numerator,root_den=r.denominator,error_upper_num=num,error_den=10**12,**details))
        total=sum((Q(x['root_num'],x['root_den'])**4*Q(ts[x['i']+1]-ts[x['i']],T) for x in rows),Q(0))
        data=dict(source=src,proposal=proposed,start=lo,stop=end,rows=rows,integral_upper=[total.numerator,total.denominator],complete=i+1==end)
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(data,indent=2));tmp.replace(dest)
        print(i,num/1e12,float(total),details['nx'],details['nt'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('proposed');p.add_argument('out');p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=10000)
    a=p.parse_args();run(a.src,a.proposed,a.out,a.start,a.stop)


"""True-flow Fourier error on a prefix using signed interval products and dissipative interpolation."""
from trajectory import here, np, json, seedpath
from certify_jumps import start as initial_coefficients
from certify_schur import conv, updiv, upper_abs
from itertools import combinations
from math import ceil, log2, isfinite
from fractions import Fraction as Q
from flint import arb,ctx
from hashlib import sha256
import argparse

DEN=2**48
G=1.00000001

def bound(n):
    return G*float(n)+1.e-175

def read(n):
    return json.loads((here/(n+'.json')).read_bytes())

def addvec(a,b):
    if len(a)<len(b):
        return addvec(b,a)
    i=(len(a)-len(b))//2
    c=a.copy()
    for n,v in enumerate(b):
        c[n+i]+=v
    return c

def total(a):
    return [upper_abs(x,y)+e for x,y,e in zip(*a)]

def product(a,b):
    x,y,e=a
    u,v,f=b
    # Reuse exact integer polynomial multiplications in a three-product complex multiplication.
    xu=conv(x,u)
    yv=conv(y,v)
    mixed=conv([x1+y1 for x1,y1 in zip(x,y)],[u1+v1 for u1,v1 in zip(u,v)])
    radius=conv(total(a),f)
    core=[upper_abs(u1,v1) for u1,v1 in zip(u,v)]
    cross=conv(e,core)
    re=[(h-i)//DEN for h,i in zip(xu,yv)]
    im=[(j-h-i)//DEN for j,h,i in zip(mixed,xu,yv)]
    return re,im,[updiv(g+h,DEN)+2 for g,h in zip(radius,cross)]

def scaled(a,m,d=1):
    x,y,e=a
    return ([t*m//d for t in x],[t*m//d for t in y],
            [updiv(t*abs(m),d)+(2 if d!=1 else 0) for t in e])

def primitive(a):
    x,y,e=a
    m=len(x)//2
    re=[];im=[];rr=[]
    for k,(u,v,f) in enumerate(zip(x,y,e),-m):
        re.append(v//k if k else 0)
        im.append(-u//k if k else 0)
        rr.append(updiv(f,abs(k))+2 if k else 0)
    return re,im,rr

def field(a,b,tail):
    c=np.concatenate([np.zeros_like(tail[:2]),tail])
    c[0]=(a+b)*.5-tail[::2].sum(axis=0)
    c[1]=(b-a)*.5-tail[1::2].sum(axis=0)
    mag=lambda s:abs(s.real)+abs(s.imag)
    eps=bound(50*len(c)*2**-52)*(mag(a)+mag(b)+mag(tail).sum(axis=0))+1.e-180
    rad=G*(mag(c[1:]).sum(axis=0)+2*eps)+1e-175
    return field_center(c[0],rad)

def field_center(z,rad):
    K=len(z)-1
    r=[round(float(t)*DEN) for t in z.real]
    s=[round(float(t)*DEN) for t in z.imag]
    u=[ceil(float(t)*DEN)+2 for t in rad]
    v=([-(k*s[k]) for k in range(K+1)],[k*r[k] for k in range(K+1)],[k*u[k] for k in range(K+1)])
    w=([-k*k*r[k] for k in range(K+1)],[-k*k*s[k] for k in range(K+1)],[k*k*u[k] for k in range(K+1)])
    def realfield(f):
        x,y,e=f
        return x[:0:-1]+x,[-t for t in y[:0:-1]]+y,e[:0:-1]+e
    return realfield(v),realfield(w)

def columns(v,w,S):
    v2=product(v,v)
    v3=product(v2,v)
    H=tuple(addvec(x,y) for x,y in zip(product(w,w),scaled(product(v2,v2),-1,2)))
    A=total(tuple(addvec(x,y) for x,y in zip(primitive(H),scaled(product(v,w),-5))))
    B=total(scaled(v2,-5,2))
    v=total(v);w=total(w);c3=total(v3)
    K=len(v)//2
    def moment(g,n):
        m=len(g)//2
        return bound(sum(t*abs(k-m)**n for k,t in enumerate(g))/DEN)
    a0,a1,b0,b1=moment(A,0),moment(A,1),moment(B,0),moment(B,1)
    V,W,J=moment(v,0),moment(w,0),moment(w,1)
    W1 = moment(v,1)
    V3 = moment(c3,0)
    stop=max(16384,8*K+1)
    def far(j):
        # D has no zero mode. All convolution denominators lie above j-support.
        def r(g,m):
            return bound(((V+W1/S)*g/(j-m)+V*g/S)/(1+j/S))
        return bound((a0+a1/(S+j)+2*r(V3,3*K))/j**3+(b0+b1/(S+j)+2*r(W,K))/j**2)
    while far(stop+1)>=.875:
        stop*=2
    js=np.arange(stop+1,dtype=float)
    def convden(g):
        m=len(g)//2
        inv=[updiv(2**40,abs(i)) if i else 0 for i in range(-m,stop+m+1)]
        f=conv(g,inv)[2*m:2*m+stop+1]
        amount=np.array(f,dtype=float)/(2**40*DEN)*G+1.e-175
        return G*((V+W1/S)*amount+V*moment(g,0)/S)/(1+js/S)
    positive=G*(js*(a0+a1/(S+js)+2*convden(c3))+
                js**2*(b0+b1/(S+js)+2*convden(w)))
    val=positive-(.875-1.e-10)*js**4
    return bound(max(0,max(val))),[0.,V,W,J],int(np.argmax(val))

def nonlinear(times,r,S):
    # coeff[b] bounds the coefficient of E*(P/E)^(b/4).
    coeff=[0.]*4
    for factor,orders in [(2.5,[1,1,2]),(1.,[1,2,2]),(.5,[1,1,1,1,1])]:
        count=len(orders)
        for n in range(2,count+1):
            for subset in combinations(range(count),n):
                for diff in range(-1,count):
                    g=factor/(S if diff>=0 else 1)
                    b=0
                    for j,p0 in enumerate(orders):
                        p=p0+int(j==diff)
                        if j in subset:
                            b+=p-1
                            g*=S
                        else:
                            g*=times[p]
                    assert b<=3
                    coeff[b]+=g*r**(n-1)
    # Each of the three nonconstant powers in Young's inequality uses 1/32 of P.
    value=bound(coeff[0])
    for j in (1,2,3):
        beta=j/4
        a=bound(coeff[j])
        value+=bound((1-beta)*a*(32*beta*a)**(beta/(1-beta)))
    return bound(value)

def initial(z,S):
    seed=json.loads(seedpath.read_bytes())
    x,y,d=initial_coefficients(seed)
    err=Q(0)
    for k,v in enumerate(z):
        e=abs(Q.from_float(float(v.real))-Q(int(x[k]) if k<len(x) else 0,d))
        e+=abs(Q.from_float(float(v.imag))-Q(int(y[k]) if k<len(y) else 0,d))
        err+=(2 if k else 1)*(1+Q(k,S))*e
    for _,k in seed['correction_basis']:
        err+=(1+Q(k,S))/seed['closure']['exact_root_box_radius_denominator']
    return bound(float(err))

def certify_one(lin,amplitudes,beginning,eta,h,S):
    h_up=bound(float(h))
    if lin*h_up>80:return None
    rad=2.**ceil(log2(bound((beginning+eta)*float((arb(lin)*h_up).exp().upper()))))
    for _ in range(10):
        nl=nonlinear(amplitudes,rad,S)
        if (lin+nl)*h_up>80:return None
        end=bound((beginning+eta)*float((arb(bound(lin+nl))*h_up).exp().upper()))
        if end<rad and rad<1.e-3:return rad,nl,end
        if rad>=1.e-3:return None
        rad*=2
    return None

def run_published(stop,S):
    ctx.prec=120
    m=read('cheb_adapt');d=read('fft_adapt');jumps=read('jumps_adapt')
    pp=here/'cheb_adapt.npz'
    assert sha256(pp.read_bytes()).hexdigest()==d['reference_sha256']==jumps['input_sha256']
    assert d['complete'] and len(d['rows'])==m['slices']
    rows=[];path=here/('published_prefix_W%d.json'%S)
    with np.load(pp) as ref:
        for i in range(stop):
            D=m['spatial_scale']
            cr,ci=ref['r'+str(i)],ref['i'+str(i)]
            assert D&(D-1)==0
            c=(cr+1j*ci)/D
            # Converting the finite integer coefficient rows to binary64 first incurs
            # relative real and imaginary errors below 2^-52, including the center.
            size=abs(c.real)+abs(c.imag)
            rad=G*(np.sum(size[1:],axis=0)+2**-51*np.sum(size,axis=0))+1.e-175
            v,w=field_center(c[0],rad)
            mu,amplitudes,k=columns(v,w,S)
            K=c.shape[1]-1;h=Q(m['knots'][i+1]-m['knots'][i],m['time_scale'])
            jump=jumps['rows'][i]
            jw=Q(jump['W'],jumps['rounding_denominator']);jx=Q(jump['X'],jumps['rounding_denominator'])
            jumpW1=bound(float(jw)+float((arb(float(jw))*arb(float(jx))).sqrt().upper())/S)
            beginning=bound((rows[-1]['W1_upper'] if rows else 0)+jumpW1)
            eta=bound((1+5*K/S)*d['rows'][i]['upper']['Wiener']/d['scale'])
            fit=certify_one(mu,amplitudes,beginning,eta,h,S)
            if fit is None:break
            rad,nl,end=fit
            rows.append(dict(i=i,linear_log_rate=mu,max_column=k,nonlinear_log_rate=nl,
                admissible_radius=rad,start_W1=beginning,integrated_defect_W1=eta,W1_upper=end,
                end_time=float(Q(m['knots'][i+1],m['time_scale']))))
            print(i,mu*float(h),nl*float(h),end,flush=True)
    path.write_text(json.dumps(dict(S=S,weight='1+abs(k)/S',rows=rows),indent=2))

def run(stop,S):
    ctx.prec=120
    tag=read('radau_tight');d=read('dd_all');m=read('cheb_adapt')
    rows=[];path=here/('angular_prefix_W%d.json'%S)
    if path.is_file():
        old=json.loads(path.read_bytes());rows=old['rows']
    for i in range(stop):
        a=tag['rows'][i]
        if len(rows)>=2*i+2:continue
        pp=here/'radau_tight_slabs'/('s%03d.npz'%i)
        assert sha256(pp.read_bytes()).hexdigest()==d['rows'][i]['source_sha256']
        with np.load(pp) as data:
            for j,item in enumerate(a['sub']):
                if len(rows)>2*i+j:continue
                l,r,t=[data[n+str(j)] for n in ('left','right','tail')]
                beginning=rows[-1]['W1_upper'] if rows else initial(l,S)
                h=Q(m['knots'][i+1]-m['knots'][i],m['time_scale'])*(Q(*item['end'])-Q(*item['begin']))
                v,w=field(l,r,t)
                mu,amplitudes,k=columns(v,w,S)
                eta=bound((1+5*a['K']/S)*d['rows'][i]['sub'][j]['W']/d['scale'])
                fit=certify_one(mu,amplitudes,beginning,eta,h,S)
                if fit is None:return
                rad,nl,end=fit
                rows.append(dict(i=i,j=j,linear_log_rate=mu,max_column=k,nonlinear_log_rate=nl,
                    admissible_radius=rad,start_W1=beginning,integrated_defect_W1=eta,W1_upper=end,
                    end_time=float((Q(m['knots'][i],m['time_scale'])+
                              Q(m['knots'][i+1]-m['knots'][i],m['time_scale'])*Q(*item['end'])))))
                tmp=path.with_suffix('.tmp')
                tmp.write_text(json.dumps(dict(S=S,weight='1+abs(k)/S',rows=rows),indent=2));tmp.replace(path)
                print(i,j,mu*float(h),nl*float(h),end,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--stop',default=29,type=int);p.add_argument('--weight',default=128,type=int)
    p.add_argument('--published',action='store_true')
    a=p.parse_args();(run_published if a.published else run)(a.stop,a.weight)

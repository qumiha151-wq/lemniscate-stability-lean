"""Uniform spatial minimum of the integrated angle path on final time windows."""
from certify_reference_lift import *

def cheb(n,x):
    T=[Q(1),x]
    for j in range(2,n): T.append(2*x*T[-1]-T[-2])
    return T

def run(ref='cheb_adapt',lift='exact_lift',out='terminal_windows',n=16384,nt=96):
    ctx.prec=140
    meta=json.loads((here/(ref+'.json')).read_bytes());raw=np.load(here/(ref+'.npz'))
    known=json.loads((here/(lift+'.json')).read_bytes());i=meta['slices']-1;den=meta['spatial_scale']
    r,im,S=[raw[c+str(i)] for c in ('r','i','s')]
    p,m=[x-1 for x in r.shape]; assert p<=16 and nt%8==0
    sc=[[Q.from_float(float(v)) for v in a] for a in S]
    rhoHi=8*af(sc[0][0]+sum(abs(y[0]) for y in sc[1:])).exp()
    ellVel=af(sum(abs(sc[l][0])*l*l for l in range(1,len(S))))
    centerVel=af(sum(abs(sc[l][1])*l*l for l in range(1,len(S))))
    thetaVel=sum((arb(sum((1 if j==0 else 2)*(int(r[l,j])**2+int(im[l,j])**2) for j in range(m+1))).sqrt()*l*l/den for l in range(1,p+1)),arb(0))
    vel=centerVel+2*rhoHi*(ellVel+thetaVel)
    eL=arb(known['log_scale_error_upper'])/known['output_scale'];eC=arb(known['center_error_upper'])/known['output_scale']
    diff=2*rhoHi*eL.expm1()+eC
    cap=[arb(sum(abs(int(r[l,j]))+abs(int(im[l,j])) for l in range(p+1)))*(1 if j==0 else 2)/den for j in range(m+1)]
    normv=sum((c*j for j,c in enumerate(cap)),arb(0));sig=arb(4)/m
    expo=sum((c*(j*sig).sinh() for j,c in enumerate(cap)),arb(0))
    trunc=4*(expo-n*sig/2).exp()/(1-(-sig).exp());inter=rhoHi*normv*(arb.pi()/n)**2/2
    kk=np.fft.fftfreq(n)*n;mask=(kk!=0)&(abs(kk)<n/2);lower=[]
    for q in range(nt):
        x=Q(2*q+1,2*nt);T=cheb(p+1,x)
        def eval_row(A,j):
            return sum(T[l]*int(A[l,j]) for l in range(len(T)))/den
        z=np.array([complex(float(eval_row(r,j)),float(eval_row(im,j))) for j in range(m+1)])
        rho=8*af(sum(t*s[0] for t,s in zip(T,sc))).exp()
        cy=af(sum(t*s[1] for t,s in zip(T,sc)))
        theta,e=physical(spec_array(z,n),up(16*U*l2(z)));sn,es=real_sin(theta.real)
        h,he=back(sn,up(e+es));aa=np.zeros(n,complex);aa[mask]=h[mask]/(1j*kk[mask]);y=transform(aa,True).real
        arrerr=2*up(he+16*U*l2(h))+up(sqrt(n)*FFTERR*l2(aa))
        lower.append(denom_lower(cy+rho*arb(float(y.min()))-rho*(arb(arrerr)+trunc)-diff-inter-vel/(2*nt)))
    t0,t1=[Q(v,meta['time_scale']) for v in meta['knots'][-2:]]
    bounds=[]
    for b in (0,Q(1,4),Q(1,2),Q(3,4),Q(7,8)):
        ts=t0+(1+b)*(t1-t0)/2;lo=min(lower[int(nt*b):])
        bounds.append(dict(start=[ts.numerator,ts.denominator],stop=[t1.numerator,t1.denominator],
             cheb_start=str(b),minimum_lower=lo,gap_over_initial_lower=lo-221498412084*10**6))
    doc=dict(source=ref,lift=lift,slab=i,mesh=n,temporal_cells=nt,scale=10**18,integrated_path=True,
             interval_bounds=bounds,temporal_lipschitz_upper=denom_upper(vel),lattice_lower=lower)
    (here/(out+'.json')).write_text(json.dumps(doc,indent=2))
    print([(b['cheb_start'],b['gap_over_initial_lower']/1e18) for b in bounds],flush=True)

if __name__=='__main__':run()

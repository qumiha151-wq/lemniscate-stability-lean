"""Enclose the physical height of the specified angular path with its scale and center integrated in time."""
from fft_residual import *
from certify_center import real_sin
from fractions import Fraction as Q
def af(q):return arb(q.numerator)/q.denominator
def exactsc(x):return Q.from_float(float(x))
def denom_upper(a):
    return int((a.upper()*10**18).ceil().unique_fmpz())
def denom_lower(a):
    return int((a.lower()*10**18).floor().unique_fmpz())
def run(ref,center,angular,out,n):
    ctx.prec=128;meta=json.loads((here/(ref+'.json')).read_bytes());raw=np.load(here/(ref+'.npz'));D=meta['spatial_scale'];N=meta['slices'];last=N-1
    cen=json.loads((here/(center+'.json')).read_bytes());ang=json.loads((here/(angular+'.json')).read_bytes())
    assert cen['complete'] and cen['start']==0 and cen['stop']==N and ang['complete'] and len(ang['rows'])==N
    mem=[Q(0),Q(0)];jump=[Q(0),Q(0)];TV=Q(0)
    for i in range(N):
        S=raw['s'+str(i)];ss=[[exactsc(S[l,j]) for l in range(len(S))] for j in (0,1)]
        left=[sum((-1)**l*c for l,c in enumerate(y)) for y in ss]
        for j in (0,1):jump[j]+=abs(left[j]-mem[j])
        mem=[sum(y) for y in ss];TV+=2*sum(l*abs(c) for l,c in enumerate(ss[1]))
    rl=af(Q(ang['totals']['log_scale'],ang['scale'])+jump[0]);rc=af(Q(cen['total'],cen['scale']));variation=af(TV)
    Cerr=af(jump[1])+rc+rl.expm1()*(rc+variation);rho=8*af(mem[0]).exp();Perr=2*rho*rl.expm1()
    r=raw['r'+str(last)].astype(object).sum(axis=0);im=raw['i'+str(last)].astype(object).sum(axis=0)
    m=len(r)-1;k=np.arange(m+1,dtype=float);z=(np.array(r,dtype=float)+1j*np.array(im,dtype=float))/D
    e0=up(16*U*l2(z));s,es=physical(spec_array(z,n),e0)
    ss,er=real_sin(s.real);hat,he=back(ss,up(es+er));kk=np.fft.fftfreq(n)*n;mask=(kk!=0)&(abs(kk)<n/2)
    aa=np.zeros(n,complex);aa[mask]=hat[mask]/(1j*kk[mask]);y=transform(aa,True).real
    # Weighted sum after primitive: sum_{j nonzero} j^-2=pi^2/3<4.
    spect_err=2*up(he+16*U*l2(hat));eval_err=up(sqrt(n)*FFTERR*l2(aa))
    sigma=arb(4)/m;bound=arb(0);normv=arb(0)
    for j in range(1,m+1):
        c=arb(2*(abs(int(r[j]))+abs(int(im[j]))))/D
        bound+=c*(j*sigma).sinh();normv+=j*c
    # All true Fourier coefficients beyond Nyquist plus their aliases are covered.
    trunc=4*(bound-n*sigma/2).exp()/(1-(-sigma).exp())
    endpoint_err=rho*(arb(spect_err)+arb(eval_err)+trunc)+Cerr+Perr
    gridmin=float(np.min(y));val=af(mem[1])+rho*arb(gridmin)
    inter=rho*normv*(arb.pi()/n)**2/2
    low=val-endpoint_err-inter;high=val+endpoint_err
    doc=dict(reference=ref,center_residual=center,angle_residual=angular,n=n,output_scale=10**18,angular_path_with_integrated_lift=True,
             genuine_nonlinear_PDE_endpoint=False,log_scale_error_upper=denom_upper(rl),center_error_upper=denom_upper(Cerr),
             radius_times_primitive_error_upper=denom_upper(Perr),angular_path_terminal_min_lower=denom_lower(low),angular_path_terminal_min_upper=denom_upper(high),
             angular_spatial_sampling_error_upper=denom_upper(inter),center_polynomial_total_variation_upper=denom_upper(variation),log_interface_jumps=[jump[0].numerator,jump[0].denominator],
             center_interface_jumps=[jump[1].numerator,jump[1].denominator])
    (here/(out+'.json')).write_text(json.dumps(doc,indent=2));print(doc)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('ref');p.add_argument('center');p.add_argument('angular');p.add_argument('out');p.add_argument('--mesh',type=int,default=32768)
    a=p.parse_args();run(a.ref,a.center,a.angular,a.out,a.mesh)


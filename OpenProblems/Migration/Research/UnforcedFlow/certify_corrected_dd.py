"""Componentwise double-double error propagation and frequency-resolved source bounds."""
from radau_corrector import (here,np,json,argparse,expand,combine,rules,residual,Q,up,sqrt,ctx)
from geometric_load import read,bounds
from hashlib import sha256
from corrected_input_checks import verify
from time import sleep

OP=2.**-96
FFT=2.**-88
# DD arithmetic on normalized inputs. These roundoff constants exceed
# 1000 and 260000 binary64 u^2 respectively, with u=2^-53.

def check(base,low,h,Vc,Wc,Uc):
    ctx.prec=170
    max_range=verify(base,low)
    p=max(len(base[2]),len(low[2]))+1;K=max(len(base[0]),len(low[0]))-1
    n=1<<(max(256,10*K+1)-1).bit_length()
    assert p<=24 and K**4<=2**53 and n<=131072
    c1=expand(base,p,K);c2=expand(low,p,K);C=np.empty_like(c1)
    combine((p+1)*(K+1),c1,c2,C)
    k=np.arange(K+1,dtype=float)
    cap=1.00000001*np.sum(abs(c1)+abs(c2),axis=-1)+1e-177
    # Bound the input magnitudes of the two stitched low-degree coefficients,
    # then include the one DD addition of the high and low coefficient layers.
    total=np.sum(cap,axis=0)*1.00000001
    errors=OP*cap*3+1e-176
    errors[:2]+=up(30*p*OP)*total
    mag=1.00000001*(cap+errors)
    idx=np.arange(p+1,dtype=float)[:,None]
    E=(np.sum(errors+8*(p+1)*OP*mag,axis=0))*1.00000001+1e-177
    Edt=up(4*np.sum(idx**2*(errors+8*(p+1)*OP*mag)))
    A=np.sum(mag,axis=0)*1.00000001
    def win(z):return up(2*np.sum(z))
    def L2(z):return up(sqrt(up(2*np.sum(z*z))))
    v1,w1,m4=[win(A*k**a) for a in (1,2,4)]
    v2,w2=[L2(A*k**a) for a in (1,2)]
    # The reference pointwise caps are proved for the geometric radial clock.
    # Include the norm of the additive correction in angular derivatives.
    kl=np.arange(len(low[0]),dtype=float)
    cb=bounds(*low)
    V=min(v1,up(Vc+2*np.sum(cb*kl)))
    W=min(w1,up(Wc+2*np.sum(cb*kl**2)))
    # General L2->L-infinity bound for D works for all supplied polynomials.
    H2=up(W*w2+.5*V**3*v2)
    DH=up(2*H2)
    ev=up(win(k*E)+3*OP*v1+FFT*v1)
    ew=up(win(k*k*E)+3*OP*w1+FFT*w1)
    ev2=up((2*V+ev)*ev+4*OP*(V+ev)**2)
    eh=up((2*W+ew)*ew+.5*(2*V*V+ev2)*ev2+16*OP*((W+ew)**2+(V+ev)**4))
    # The nonzero reciprocal table is produced by one correction of a binary64
    # quotient. Its relative error is < OP. The L2-to-l1 norm of D is <2.
    edh=up(2*(eh+FFT*(H2+eh)+4*OP*(H2+eh)) + 2*FFT*(H2+eh)*(1+4*FFT))
    eN=up(2.5*((V**2+ev2)*ew+W*ev2)+ev*DH+(V+ev)*edh+
          20*OP*((V+ev)**2*(W+ew)+(V+ev)*(DH+edh)))
    N2=up(2.5*V**2*w2+v2*DH)
    # h is dyadic with at most 104 significant bits. Its two-part
    # conversion is exact. The same is true of every integer Fourier k^4.
    assert h.denominator&(h.denominator-1)==0 and h.numerator.bit_length()<=104
    height=up(float(h))
    dtabs=up(4*np.sum(idx**2*mag))
    lin=up(Edt+height*win(k**4*E)+10*OP*(dtabs+height*m4))
    eta=up(2*(lin+height*(eN+FFT*(N2+eN)+12*OP*(N2+eN))+4*OP*(dtabs+height*(m4+N2)))+1e-150)
    # Account for the final high/low-to-binary64 conversion by relative
    # inflation of the measured residual. Underflow is negligible.
    quad=rules(p);rv=residual(C,h,[(x,dx) for x,dx,_ in quad])
    energy=np.sum(np.array([w for _,_,w in quad])[:,None]*abs(rv)**2,axis=0)
    modes=np.arange(5*K+1)
    bands=[]
    for left,right in zip((0,1,8,32,128,512,2048,8192),(1,8,32,128,512,2048,8192,5*K+1)):
        ix=(left<=modes)&(modes<right)
        if not np.any(ix):continue
        rms=up(sqrt(up(2*np.sum(energy[ix])-(energy[0] if left==0 else 0))))
        bands.append(dict(low=left,high=min(right,5*K+1),rms_upper=rms))
    raw=up(sqrt(up(2*np.sum(energy)-energy[0])))
    vxxN=up(w2+V*v2)
    # The direct angular position source is D(i*T*R). Two
    # integrations by parts attenuate every high-frequency residual band.
    direct=eta;closure=eta
    for b in bands:
        a=b['low'];q=b['rms_upper']
        if a:
            direct+=min(1,up(1/a+(V+2*vxxN)/a**2))*q
            closure+=min(1,up(vxxN/a**2))*q
        else:
            direct+=q;closure+=q
    return dict(p=p,K=K,bands=bands,roundoff=eta,max_range=max_range,angular_rms=up(raw+eta),
                direct_normal=up(direct),mean_tangent=up(closure),V=V,W=W,V_L2=v2,W_L2=w2)

def run(lowtag,stop,start=0,output=None,wait=False):
    raw=read('radau_tight');m=read('cheb_adapt');c=read('curvature_caps')
    name=output or lowtag+'_source';dest=here/(name+'.json')
    rows=read(name)['rows'] if dest.exists() else []
    assert not rows or rows[0]['i']==start
    for i in range(start+len(rows),stop):
        low=here/(lowtag+'_slabs')/('s%03d.npz'%i);hi=here/'radau_tight_slabs'/('s%03d.npz'%i)
        # The proposal writer updates metadata after closing its NPZ.
        if wait:
            while True:
                try:
                    if i<len(read(lowtag)['rows']):break
                except json.JSONDecodeError:
                    pass
                sleep(2.)
        if not low.is_file():break
        subs=[]
        with np.load(hi) as f,np.load(low) as g:
            for j,sub in enumerate(raw['rows'][i]['sub']):
                base=[f[n+str(j)] for n in ('left','right','tail')]
                corr=[g[n+str(j)] for n in ('left','right','tail')]
                h=Q(m['knots'][i+1]-m['knots'][i],m['time_scale'])*(Q(*sub['end'])-Q(*sub['begin']))
                cp=c['rows'][2*i+j];r=cp['root']
                out=check(base,corr,h,cp['V']*r,cp['W']*r*r,cp['U']*r**3)
                subs.append(out)
                print(i,j,out['roundoff'],out['direct_normal'],out['mean_tangent'],flush=True)
        rows.append(dict(i=i,high_sha256=sha256(hi.read_bytes()).hexdigest(),
                         low_sha256=sha256(low.read_bytes()).hexdigest(),sub=subs))
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(dict(start=start,rows=rows),indent=2));tmp.replace(dest)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('low');p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=227)
    p.add_argument('--output');p.add_argument('--wait',action='store_true')
    a=p.parse_args();run(a.low,a.stop,a.start,a.output,a.wait)

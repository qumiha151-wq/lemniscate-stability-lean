"""Transfer the closed geometric reference, its scalar clocks, and its normal sources to the correction."""
from geometric_load import here,read,bounds,np,json,Q,up,arb,ctx
from normal_budget import initial_coefficients,seedpath
from math import sqrt,pi
from hashlib import sha256
from corrected_input_checks import verify

def initial(hi,lo):
    seed=json.loads(seedpath.read_bytes());x,y,D=initial_coefficients(seed)
    q=Q(0)
    for k in range(max(len(x),len(hi),len(lo))):
        a,b=hi[k] if k<len(hi) else 0j,lo[k] if k<len(lo) else 0j
        re=Q(int(x[k]) if k<len(x) else 0,D)
        im=Q(int(y[k]) if k<len(y) else 0,D)
        re-=Q.from_float(float(a.real))+Q.from_float(float(b.real))
        im-=Q.from_float(float(a.imag))+Q.from_float(float(b.imag))
        q+=(1 if k==0 else 2)*(abs(re)+abs(im))
    return up(float(q+Q(2,seed['closure']['exact_root_box_radius_denominator'])))

def run(tag,source=None):
    ctx.prec=140
    source=source or tag+'_source';src=read(source)
    tm=read('transport_complete');cc=read('curvature_caps');geom=read('physical_tube')
    orig=read('geometric_load');base=read('cheb_adapt')
    scalar=cy=clock=0.;g0=None;gmass=0.;rows=[];previous=[None,None];first=None
    proof=read('kernel_provenance')
    for q in proof['records']:
        if proof.get('fresh_local_build'):
            assert '-fno-fast-math' in proof['flags'] and '-ffp-contract=off' in proof['flags']
        else:
            assert q['equal_sections']['.text'] and q['equal_sections']['.rdata']
        archive=here/'frozen_binaries'/q['binary']
        binary=archive if archive.exists() else here/q['binary']
        assert sha256(binary.read_bytes()).hexdigest()==q['binary_sha256']
        assert sha256((here/q['source']).read_bytes()).hexdigest()==q['source_sha256']
        assert sha256((here/'dd_spectral.c').read_bytes()).hexdigest()==q['include_sha256']
    for rec in src['rows']:
        i=rec['i'];hi=here/'radau_tight_slabs'/('s%03d.npz'%i);lo=here/(tag+'_slabs')/('s%03d.npz'%i)
        assert sha256(hi.read_bytes()).hexdigest()==rec['high_sha256']
        assert sha256(lo.read_bytes()).hexdigest()==rec['low_sha256']
        with np.load(hi) as f,np.load(lo) as u:
            for j,s in enumerate(rec['sub']):
                idx=len(rows);cap=cc['rows'][idx];r=cap['root'];old=geom['rows'][idx]
                tr=tm['rows'][idx];h=up(tr['h'])
                hlow=float(tr['h'])/1.00000002
                for z,par in enumerate((f,u)):
                    a=par['left'+str(j)]
                    if previous[z] is not None:
                        b=previous[z];m=min(len(a),len(b))
                        assert np.array_equal(a[:m],b[:m]) and not np.any(a[m:]) and not np.any(b[m:])
                    previous[z]=par['right'+str(j)].copy()
                if g0 is None:
                    first=g0=initial(f['left0'],u['left0']);gmass=up(8*g0)
                hightr=[f[n+str(j)] for n in ('left','right','tail')]
                lowtr=[u[n+str(j)] for n in ('left','right','tail')]
                range_bound=verify(hightr,lowtr)
                full=bounds(*hightr)
                delt=bounds(*lowtr)
                K=max(len(full),len(delt));af=np.zeros(K);ax=np.zeros(K)
                af[:len(full)]+=full;ax[:len(delt)]+=delt
                k=np.arange(K,dtype=float)
                delta=[up(2*np.sum(ax*k**n)) for n in range(5)]
                actual=[up(2*np.sum((af+ax)*k**n)) for n in range(5)]
                def two(arr,n):return up(sqrt(2*np.sum((arr*k**n)**2)))
                V,W,J,T=actual[1:]
                V2,W2,J2=[two(af+ax,n) for n in (1,2,3)]
                dh=up(2*W2*two(ax,2)+2*V**2*V2*two(ax,1))
                du=up(pi*dh+V*delta[2]+W*delta[1])
                scalar=up(scalar+h*dh);em=up(float(arb(scalar).expm1().upper()))
                rh=up(tr['exact_new_rho_upper']*(1+em));rl=tr['exact_new_rho_lower']/(1+em)/1.00000001
                cy=up(cy+h*tr['exact_new_rho_upper']*(em*cap['U']*r**3+(1+em)*(du+cap['U']*r**3*delta[0])))
                clock=up(clock+h*tr['exact_new_rho_upper']**4*float((4*arb(scalar)).expm1().upper()))
                # Apply the explicit underflow guard to every row, including
                # transcripts generated before the range audit was separated.
                gmass=up(gmass+rh*up(s['mean_tangent']+1.e-150));g=up(gmass/rl)
                assert g<.01
                bmetric=[up(g*(7*V+13*W)/r),up(g*(9*W+6*V**2+13*J)/r**2),
                         up(g*(11*J+18*V*W+8*V**3+13*T)/r**3)]
                diff=[up(old['metric_error_normalized'][n-1]+delta[n]/r**n+bmetric[n-1]) for n in (1,2,3)]
                shape=up(7*J2+16*V*W2+12*V**2*V2+1.02*(W*W2+.5*V**3*V2+V*W2))
                weight=up(rh*sqrt(rh*(1+g)))
                direct=up(weight*up(s['direct_normal']+1.e-150));closing=up(weight*h*g*shape)
                hi=up(((5*s['p']+1)*direct+closing)/hlow)
                assert max(diff)<1e-5
                rows.append(dict(i=i,j=j,h=h,raw_degree=s['p'],range_bound=range_bound,g=g,weighted_source_integral=up(direct+closing),
                       weighted_source_sup=hi,scalar_log_difference=scalar,vertical_center_difference=cy,
                       clock_difference=clock,angle_W_difference=delta[0],rho_low=rl,rho_high=rh,
                       normalized_curvature_difference=diff))
    out=dict(initial_angular_root_difference=first,source=tag,source_certificate_sha256=sha256((here/(source+'.json')).read_bytes()).hexdigest(),kernel_provenance_sha256=sha256((here/'kernel_provenance.json').read_bytes()).hexdigest(),rows=rows)
    (here/(tag+'_geometry.json')).write_text(json.dumps(out,indent=2))
    print('completed',len(rows),'g',max(q['g'] for q in rows),'delta',rows[-1]['normalized_curvature_difference'])
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('--source');a=p.parse_args();run(a.tag,a.source)

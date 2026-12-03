"""Transfer the physical Hessian using only curvature and its first arclength derivative."""
from geometric_load import here,read,np,json,up,bounds
from math import sqrt,pi

def run():
    tag=read('radau_tight')
    phys=read('physical_tube')
    rows=[]
    for a in tag['rows']:
        i=a['i']
        with np.load(here/'radau_tight_slabs'/('s%03d.npz'%i)) as f:
            for j in range(a['count']):
                idx=len(rows);row=phys['rows'][idx];r=row['root']
                cap=bounds(*[f[k+str(j)] for k in ('left','right','tail')])
                k=np.arange(len(cap),dtype=float)/r
                # All native spatial derivatives here are normalized by the appropriate root power.
                err=row['metric_error_normalized']
                v,w,q=[up(2*np.sum(cap*k**p)+err[p-1]) for p in (1,2,3)]
                v2,w2=[up(sqrt(2*np.sum((cap*k**p)**2))+err[p-1]) for p in (1,2)]
                m=row['physical_margin']
                def loss(x,y):
                    diagonal0=.5*(2*w+y)*y+5*(v+x)**3*x
                    diagonal1=2.5*(2*v+x)*x
                    cross=3.5*(v*y+(w+y)*x)
                    return up(max(diagonal0,diagonal1)+cross)
                rv=rw=1.
                while loss(rv,0)>m*.4:rv/=2
                while loss(0,rw)>m*.4:rw/=2
                assert loss(rv,rw)<m
                # Uniform arclength primitives have L1(dx/(2pi)) -> Linfinity norm pi.
                # ||w_raw||_2/r^2 and ||v_raw||_2/r use normalized angular measure.
                V=v+rv;W=w+rw
                DH=up(pi*r*((w2+rw)**2+.5*V**2*(v2+rv)**2))
                U=up(DH+V*W)
                NL=up(1.5*V*V*W+V*U)
                rows.append(dict(i=i,j=j,root=r,reference=[v,w,q],reference_L2=[v2,w2],
                    curvature_box=[rv,rw],margin=(m-loss(rv,rw))/1.0000001,
                    U_over_root_cubed=U,N_over_root_fourth=NL))
    out=dict(min_box=np.min([r['curvature_box'] for r in rows],axis=0).tolist(),
       max_box=np.max([r['curvature_box'] for r in rows],axis=0).tolist(),
       max_normalized_U=max(r['U_over_root_cubed'] for r in rows),
       max_normalized_N=max(r['N_over_root_fourth'] for r in rows),rows=rows)
    (here/'reduced_tube.json').write_text(json.dumps(out,indent=2))
    print({k:v for k,v in out.items() if k!='rows'})

if __name__=='__main__': run()

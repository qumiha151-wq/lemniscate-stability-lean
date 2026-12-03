"""Convert the ideal angular quadratic forms to the true geometry of the closed reference."""
from geometric_load import here,np,read,bounds,up,Q,json
from math import sqrt

def run():
    tag=read('radau_tight'); tr=read('transport_complete'); lo=read('geometric_load')
    rr=read('riccati_certified'); rows=[];index=0
    for i,z in enumerate(tag['rows']):
        base=rr['rows'][i];r=base['root_num']/base['root_den']
        with np.load(here/'radau_tight_slabs'/('s%03d.npz'%i)) as data:
            for j in range(z['count']):
                rec=tr['rows'][index];ell=lo['rows'][index];assert (rec['i'],rec['j'])==(i,j)==(ell['i'],ell['j'])
                g=ell['g_upper'];cap=bounds(*[data[n+str(j)] for n in ('left','right','tail')])
                k=np.arange(len(cap),dtype=float)
                v,w,h,l=[up(2*np.sum(cap*k**t)) for t in range(1,5)]
                # u = (mean a)^{-1} integral_0^x a, with |u-x| < 13 g.
                err=np.array([up(g*(7*v+13*w)/r),up(g*(9*w+6*v*v+13*h)/r**2),
                              up(g*(11*h+18*v*w+8*v**3+13*l)/r**3)])
                v,w,h=v/r,w/r**2,h/r**3
                def loss(extra):
                    dv,dw,dj=err+extra
                    return up(max(2.5*(2*v+dv)*dv,3*(2*w+dw)*dw+3.5*(v*dj+(h+dj)*dv)+5*(v+dv)**3*dv))
                m=rec['new_margin_lower']; assert loss(0)<m
                bits=0
                while loss(2.**(-bits))>=m/2:bits+=1
                rows.append(dict(i=i,j=j,root=r,metric_error_normalized=err.tolist(),physical_margin=(m-loss(0))/1.0000001,
                                 tolerance_bits=bits,remaining_margin=(m-loss(2.**(-bits)))/1.0000001))
                index+=1
    z=dict(source='radau_tight',quadratic_form='geometric Jacobi energy on actual uniform-arclength circle',
       max_metric_loss=max(max(s['metric_error_normalized']) for s in rows),
       minimum_physical_margin=min(s['physical_margin'] for s in rows),
       uniform_tube_tolerance_bits=max(s['tolerance_bits'] for s in rows),minimum_tube_margin=min(s['remaining_margin'] for s in rows),rows=rows)
    (here/'physical_tube.json').write_text(json.dumps(z,indent=2));print({k:v for k,v in z.items() if k!='rows'})

if __name__=='__main__':run()

"""Propagate scale, center and vertical-position error from the true angular prefix bounds."""
from angular_prefix import here, read, np, json, bound, Q, arb, ctx
import argparse

def exponential(x):
    return bound(float(arb(x).exp().upper()))

def em1(x):
    return bound(float(arb(x).expm1().upper()))

def run(src,S):
    ctx.prec=120
    path=read('published_prefix_W%d'%S if src=='published' else 'angular_prefix_W%d'%S)
    meta=read('cheb_adapt');times=meta['knots'];T=meta['time_scale']
    old=np.load(here/'cheb_adapt.npz')
    if src=='published':
        lift=read('exact_lift')
    else:
        tag=read('radau_tight')
        tr=read('transport_complete')
    logerr=center=clock=0.;rows=[]
    for idx,row in enumerate(path['rows']):
        i=row['i'];j=row.get('j',0)
        h=Q(times[i+1]-times[i],T)
        if src=='published':
            D=meta['spatial_scale']
            C=(old['r'+str(i)]+1j*old['i'+str(i)])/D
            a=1.00000001*(abs(C.real)+abs(C.imag)).sum(axis=0)+1.e-180
            scalar=old['s'+str(i)][:,0]
            hi=scalar[0]+bound(sum(abs(scalar[1:])))+bound(lift['log_scale_error_upper']/lift['output_scale'])
            rho=bound(8*exponential(hi+bound(2.e-15*sum(abs(scalar)))))
        else:
            from geometric_load import bounds
            which=tag['rows'][i]['sub'][j]
            h*=Q(*which['end'])-Q(*which['begin'])
            with np.load(here/'radau_tight_slabs'/('s%03d.npz'%i)) as u:
                a=bounds(*[u[p+str(j)] for p in ('left','right','tail')])
            rho=tr['rows'][idx]['exact_new_rho_upper']
        h=bound(float(h))
        k=np.arange(len(a),dtype=float)
        V=bound(2*np.sum(k*a));W=bound(2*np.sum(k*k*a))
        E=row['W1_upper']
        g=bound(row['linear_log_rate']+row['nonlinear_log_rate'])
        # Dissipation left over after assigning 3/32 to the nonlinear Young terms.
        diss=bound(32*(row['start_W1']+h*g*E+row['integrated_defect_W1']))
        dv=bound(S*E)
        w1=bound(S*(h*E)**.75*diss**.25)
        w2=bound(S*S*E**1.5*(h*diss)**.5)
        dh=bound(2*W*w1+w2+2*(V+dv)**3*h*dv)
        logerr=bound(logerr+dh)
        du=bound((V+dv)*w1+h*W*dv+dh)
        u=bound(V*W+W*W+.5*V**4)
        center=bound(center+rho*(exponential(logerr)*(du+h*u*E)+h*u*em1(logerr)))
        clock=bound(clock+h*rho**4*em1(4*logerr))
        y=bound(center+2*rho*(em1(logerr)+exponential(logerr)*E))
        rows.append(dict(i=i,j=j,normalized_time=row['end_time'],logscale_error=logerr,
                         vertical_center_error=center,vertical_position_error=y,physical_clock_error=clock))
    out=dict(source=src,rows=rows)
    dest=here/(src+'_prefix_geometry_W%d.json'%S)
    dest.write_text(json.dumps(out,indent=2))
    print(rows[-1])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',choices=['published','radau']);p.add_argument('--weight',type=int,default=128)
    a=p.parse_args();run(a.source,a.weight)

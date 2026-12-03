"""Compute the weighted physical load on the continuous, exactly closed Radau reference."""
from normal_budget import here,np,json,constants,true_initial
from fractions import Fraction as Q
from flint import arb,ctx
from math import sqrt
from hashlib import sha256
G=1.00000001
def up(x): return G*float(x)+1e-175
def read(n):return json.loads((here/(n+'.json')).read_bytes())
def bounds(l,r,tail):
    a=np.concatenate((np.zeros_like(tail[:2]),tail),axis=0)
    a[0]=(l+r)/2-tail[::2].sum(axis=0)
    a[1]=(r-l)/2-tail[1::2].sum(axis=0)
    mag=lambda x: abs(x.real)+abs(x.imag)
    err=(mag(l)+mag(r)+mag(tail).sum(axis=0))*(50*len(a)*2**-52)+1e-185
    return G*(mag(a).sum(axis=0)+2*err)
def run():
    ctx.prec=160;constants()
    src=read('radau_tight');dd=read('dd_all');cl=read('closure_nodes')
    tr=read('transport_complete');base=read('cheb_adapt');ric=read('riccati_certified')
    assert all(d['complete'] for d in (src,dd,cl,ric)) and tr['all_pass']
    assert len(src['rows'])==len(dd['rows'])==len(cl['rows'])==len(ric['rows'])==227
    assert sha256((here/'dd_spectral.c').read_bytes()).hexdigest()==dd['kernel_sha256']
    assert sha256((here/'dd_closure_kernel.c').read_bytes()).hexdigest()==cl['kernel_sha256']
    times=base['knots'];tdiv=base['time_scale'];rows=[];rate=[]
    for i,r in enumerate(src['rows']):
        root=ric['rows'][i];power=Q(root['root_num'],root['root_den'])**4
        for z in r['sub']:
            h=Q(times[i+1]-times[i],tdiv)*(Q(*z['end'])-Q(*z['begin']))
            rate.append(power*h)
    exponent=sum(rate);remain=exponent;start=0;prev=None
    for i,r in enumerate(src['rows']):
        ns=here/'radau_tight_slabs'/('s%03d.npz'%i)
        assert sha256(ns.read_bytes()).hexdigest()==dd['rows'][i]['source_sha256']
        with np.load(ns) as a:
            for j,z in enumerate(r['sub']):
                v=tr['rows'][start];assert v['i']==i and v['j']==j
                l,r1,t=[a[k+str(j)] for k in ('left','right','tail')]
                if prev is not None:
                    m=min(len(prev),len(l))
                    assert np.array_equal(prev[:m],l[:m]) and not np.any(prev[m:]) and not np.any(l[m:])
                prev=r1.copy()
                rho_hi=up(v['exact_new_rho_upper']);rho_lo=v['exact_new_rho_lower']/G
                defect=up(dd['rows'][i]['sub'][j]['L2']/dd['scale'])
                g0=up(cl['rows'][i]['sub'][j]['upper']/cl['denominator'])
                g=up(rho_hi/rho_lo*(g0+defect));assert g<.01
                cap=bounds(l,r1,t);k=np.arange(len(cap),dtype=float)
                V,W=[up(2*np.sum(cap*k**n)) for n in (1,2)]
                v2,w2,j2=[up(sqrt(2*np.sum((cap*k**n)**2))) for n in (1,2,3)]
                shape=up(7*j2+16*V*w2+12*V**2*v2+1.02*(W*w2+.5*V**3*v2+V*w2))
                gain=up(float((arb(remain.numerator)/remain.denominator).exp().upper()))
                measure=up(sqrt(rho_hi*(1+g)))
                weight=up(gain*measure*rho_hi)
                if start==0:
                    _,e=true_initial(l)
                    # D from L2 to L2 has norm one and both vertical/horizontal components
                    # are accounted for by the complex norm of the tangent.
                    init=up(8*e*gain*measure)
                rows.append(dict(i=i,j=j,g_upper=g,propagator_weight=gain,
                      integrable_angular_load=up(weight*defect),integrable_closure_load=up(weight*v['h']*g*shape)))
                remain-=rate[start];start+=1
    assert remain==0 and start==len(rate)==len(tr['rows'])
    angular=up(sum(x['integrable_angular_load'] for x in rows))
    closing=up(sum(x['integrable_closure_load'] for x in rows))
    ex=float(arb(exponent.numerator)/exponent.denominator)
    rho=tr['rows'][-1]['exact_new_rho_lower']/G
    result=dict(scope='weighted source norm ds/(2pi) along the closed reference; exponent from transported angular Hessian form',
      exponent_upper=up(ex),angular_load=angular,closure_load=closing,initial_load=init,
      weighted_total=up(init+angular+closing),terminal_normalized=up((init+angular+closing)/sqrt(rho*(1-rows[-1]['g_upper']))),
      max_continuous_g=max(s['g_upper'] for s in rows),rows=rows)
    (here/'geometric_load.json').write_text(json.dumps(result,indent=2))
    print({k:v for k,v in result.items() if k!='rows'})
if __name__=='__main__':run()

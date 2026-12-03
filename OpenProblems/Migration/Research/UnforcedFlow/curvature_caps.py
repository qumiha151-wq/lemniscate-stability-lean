"""Pointwise curvature, curvature gradient and tangential speed on the reduced Hessian tube."""
from geometric_load import here,read,np,json,up
from fft_residual import transform,spec_array,FFTERR,ctx
from math import pi,sqrt

def row(data,j,old):
    l,r,tail=[data[k+str(j)] for k in ('left','right','tail')]
    scale=old['root']
    c=np.concatenate([np.zeros_like(tail[:2]),tail])
    c[0]=.5*(l+r)-tail[::2].sum(axis=0);c[1]=.5*(r-l)-tail[1::2].sum(axis=0)
    mag=lambda z:abs(z.real)+abs(z.imag)
    er=(mag(l)+mag(r)+mag(tail).sum(axis=0))*(50*len(c)*2**-52)+1.e-175
    rad=1.00000001*(mag(c[1:]).sum(axis=0)+2*er)+1.e-170
    K=len(l)-1;k=np.arange(K+1,dtype=float)/scale
    n=1<<(max(256,16*K)-1).bit_length()
    assert 16*K<=n<=131072
    vals=[];delta=[];rms=[];drms=[];norm=[]
    for p in (1,2,3):
        co=c[0]*(1j*k)**p
        field=transform(spec_array(co,n),True).real
        vals.append(field)
        drms.append(up(sqrt(2*np.sum((k**p*rad)**2))+old['metric_error_normalized'][p-1]))
        delta.append(up(2*sum(k**p*rad)+old['metric_error_normalized'][p-1]))
        rms.append(up(sqrt(2*np.sum(abs(co)**2))+drms[-1]))
        norm.append(up(2*sum(mag(co))+delta[-1]))
    v,w,jj=vals
    h=transform(w*w-.5*v**4,False);kk=np.fft.fftfreq(n)*n
    mask=kk!=0;h[0]=0;h[mask]/=1j*kk[mask]
    u=scale*transform(h,True).real-v*w
    # sqrt(n) FFTERR < 7.3e-11. Include modal multipliers, pointwise arithmetic
    # and both transforms of the primitive with a common 1e-8 allowance.
    lowerr=up(1e-8*(1+max(norm)))
    uerr=up(1e-8*(1+scale)*(1+norm[0]+norm[1])**4)
    v0,w0,q0=[up((np.max(abs(a))+lowerr)/(1-5*(K/n)**2)) for a in vals]
    vbar,wbar,qbar=[up(x+y) for x,y in zip((v0,w0,q0),delta)]
    m=old['physical_margin']
    def loss(a,b):
        return up(max(.5*(2*wbar+b)*b+5*(vbar+a)**3*a,2.5*(2*vbar+a)*a)+
                  3.5*(vbar*b+(wbar+b)*a))
    a=b=1.
    while loss(a,0)>=.4*m:a/=2
    while loss(0,b)>=.4*m:b/=2
    assert loss(a,b)<m
    V=up(vbar+a);W=up(wbar+b)
    rv=up(rms[0]+a);rw=up(rms[1]+b)
    dv=up(drms[0]+a);dw=up(drms[1]+b)
    # D on mean-normalized L1 into Linfinity has norm pi.
    dh=up(2*rw*dw+2*V**2*rv*dv)
    U=up((np.max(abs(u))+uerr)/(1-5*(4*K/n)**2)+pi*scale*dh+
         V*(delta[1]+b)+w0*(delta[0]+a))
    N=up(1.5*V**2*W+V*U)
    return dict(root=scale,reference=[vbar,wbar,qbar],curvature_box=[a,b],remaining_margin=(m-loss(a,b))/1.0000001,
                V=V,W=W,U=U,N=N,grid=n)

def run():
    ctx.prec=128
    tag=read('radau_tight');base=read('physical_tube');dest=here/'curvature_caps.json'
    rows=json.loads(dest.read_bytes())['rows'] if dest.exists() else []
    for spec in tag['rows']:
        i=spec['i']
        if len(rows)>=2*i+2:continue
        with np.load(here/'radau_tight_slabs'/('s%03d.npz'%i)) as f:
            for j in range(spec['count']):
                if len(rows)>2*i+j:continue
                rows.append(dict(i=i,j=j,**row(f,j,base['rows'][len(rows)])))
        tmp=dest.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(rows=rows,complete=len(rows)==454),indent=2));tmp.replace(dest)
    print('maxima',{k:max(r[k] for r in rows) for k in ('V','W','U','N')})
if __name__=='__main__':run()

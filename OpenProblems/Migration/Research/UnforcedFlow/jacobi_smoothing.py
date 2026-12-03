"""Conditional Jacobi smoothing kernels on the curvature tube of unforced comparison flows."""
from geometric_load import here,read,json,np,up,arb,ctx
from math import pi,sqrt

def beta(a,b):
    return up(float((arb(a).gamma()*arb(b).gamma()/arb(a+b).gamma()).upper()))

def heat_L1(m):
    def I(k):
        return arb(2)**(-(arb(k)+1)/4)*((arb(k)+1)/4).gamma()/2
    # Integral over the whole real line, with Parseval's 1/(2 pi).
    der=16*I(2*m+6)
    if m:der+=m*m*I(2*m-2)-8*m*I(2*m+2)
    return up(float(((I(2*m)+der)/2).sqrt().upper()))

def heat_infty(m):
    u=(arb(2*m)+1)/4
    integ=arb(2)**(-u)*u.gamma()/4
    peak=arb(1) if m==0 else (arb(m)/(4*arb(1).exp()))**(arb(m)/2)
    return up(float((2*(integ+peak)+(1 if m==0 else 0)).sqrt().upper()))

def run():
    ctx.prec=144
    ref=read('curvature_caps'); assert ref['complete']
    tr=read('transport_complete');old=read('reduced_tube')
    h=np.array([s['h'] for s in tr['rows']])
    t=np.r_[0,np.cumsum(h)]
    H0,H1,H3=[heat_L1(i) for i in (0,1,3)]
    H=[heat_infty(m) for m in range(4)]
    # If the physical length ratios have log error <=.001, the change in
    # natural time speed, including the tiny reference closure metric, is <1%.
    lower=.99; maxd=.001; deltaJ=.000001
    rows=[]
    for i,row in enumerate(ref['rows']):
        r=row['root']
        past=i
        want=(maxd+deltaJ)/(lower*r**4)
        while past>0 and t[i]-t[past]<want*1.00001:past-=1
        region=ref['rows'][past:i+1]
        def norm(name,d):
            return up(max(z[name]*(z['root']/r)**d for z in region))
        V=norm('V',1);W=norm('W',2);U=norm('U',3);N=norm('N',4)
        # The high/low closed reference differs from the old one by at most
        # 1e-5 in this normalized component (checked in corrected_geometry.py).
        qref=up(max((z['reference'][2]+1e-5)*(z['root']/r)**3 for z in region))
        dw=up(max(z['curvature_box'][1]*(z['root']/r)**2 for z in region))
        j=up(H0*qref+H1*deltaJ**(-.25)*dw+4*H3*deltaJ**.25*N)
        P=up(2.5*V**2);B=up(U+5*V*W);Q=up(3*W**2+4*V*j+1.5*V**4)
        # Decrease the natural window if a sharp local change of root
        # enlarges the dimensionless coefficients.
        d=maxd
        while True:
            a2=.43
            t1=up(a2*P*pi*sqrt(d))
            t2=up(a2*B*.5*beta(.5,.75)*d**.75)
            if t1+t2<.8:break
            d/=2
        c2=up((a2+t2+2*a2*Q*d)/(1-t1-t2))
        C=[]
        for m in range(4):
            a=(2*m+1)/8
            C.append(up(H[m]*(1+P*c2*beta(.5,1-a)*sqrt(d)+
                B*(1+c2)*beta(.75,1-a)*d**.75/2+Q*d/(1-a))))
        lo=up(1./min(x['exact_new_rho_lower'] for x in tr['rows'][past:i+1]))*1.002
        rows.append(dict(i=row['i'],j=row['j'],root=r,V=V,W=W,J=j,U=U,N=N,
           scaled_coefficients=[P,B,Q],scaled_window=d,rho_inverse_upper=lo,
           C=C,Bxx=c2,past=past))
    out=dict(heat_L1=[H0,H1,H3],heat_L2_to_infty=H,rows=rows)
    (here/'jacobi_smoothing.json').write_text(json.dumps(out,indent=2))
    print('C maxima',np.max([q['C'] for q in rows],axis=0),'window minimum',min(q['scaled_window'] for q in rows))
if __name__=='__main__':run()

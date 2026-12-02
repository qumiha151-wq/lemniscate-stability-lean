"""Equiarclength tangent-angle solver for closed free elastic flow."""
from math import pi
import numpy as np
from numpy.fft import fft, ifft, fftfreq

def runclosed(theta,tend=2,factor=.25,winding=0,verbose=False,threshold=6,physical_target=np.inf,positions=False):
    n=len(theta);x=2*pi*np.arange(n)/n;k=fftfreq(n,1/n);keep=abs(k)<n/3
    ik=1j*k; lin=-k**4
    def phys(a):return ifft(a).real
    def anti(f):
        ft=fft(f);ft[1:]/=ik[1:];ft[0]=0
        return phys(ft*keep)
    raw=fft(theta-winding*x)*keep
    theta=phys(raw)+winding*x
    def non(a):
        th=phys(a)+winding*x;v=phys(ik*a)+winding;w=phys(-k*k*a);j=phys(ik**3*a)
        f=j+.5*v**3
        u=anti(-v*f)
        return fft(-1.5*v*v*w+u*v)*keep,np.mean(v*f),np.mean(-f*np.cos(th)+u*np.sin(th))
    coef={}
    def coeff(h):
        if h not in coef:
            z=h*lin; e=np.exp(z);e2=np.exp(z/2)
            lr=z[:,None]+np.exp(1j*pi*(np.arange(48)+.5)/48)[None,:]
            er=np.exp(lr)
            q=h*((np.exp(lr/2)-1)/lr).mean(axis=1).real
            f1=h*((-4-lr+er*(4-3*lr+lr**2))/lr**3).mean(axis=1).real
            f2=h*((2+lr+er*(-2+lr))/lr**3).mean(axis=1).real
            f3=h*((-4-3*lr-lr**2+er*(4-lr))/lr**3).mean(axis=1).real
            coef[h]=e,e2,q,f1,f2,f3
        return coef[h]
    def step(a,h,lr):
        e,e2,q,p1,p2,p3=coeff(h)
        d1,l1,c1=non(a); a2=e2*a+q*d1
        d2,l2,c2=non(a2); a3=e2*a+q*d2
        d3,l3,c3=non(a3); a4=e2*a2+q*(2*d3-d1)
        d4,l4,c4=non(a4)
        rho=np.exp([lr,lr+h*l1/2,lr+h*l2/2,lr+h*l3])
        return (e*a+p1*d1+2*p2*(d2+d3)+p3*d4,h*(l1+2*l2+2*l3+l4)/6,
                h*np.dot(rho,[c1,2*c2,2*c3,c4])/6,h*np.dot(rho**4,[1,2,2,1])/6)
    y=anti(np.sin(theta));low=y.min();high=y.max()
    err0=abs(np.mean(np.exp(1j*theta)));maxclose=err0;t=0;real=0;lr=0;cy=0;steps=0
    best=(-1e9,0,0,0);bestdown=(-1e9,0);minrho=1;maxrho=1;traces=[]
    oldmax=(high,0.);oldmin=(low,0.);oldgraph=(1e200,None);pair=(-1e200,0,0);graphpair=pair
    if np.cos(theta).min()>0:oldgraph=(high,0.)
    while t<tend and real<physical_target*(1-1e-11) and np.exp(lr)<threshold and steps<200000:
        th=phys(raw)+winding*x
        v=abs(phys(ik*raw)+winding).max();w=abs(phys(-k*k*raw)).max()
        h=2.**float(np.floor(np.log2(min(.0625,factor/(1+v**4+w*w)))))
        if not np.isfinite(h) or h<1e-14:break
        h=min(h,tend-t,(physical_target-real)/np.exp(4*lr))
        raw,dl,dc,dt=step(raw,h,lr);lr+=dl;cy+=dc;t+=h;real+=dt;steps+=1
        rho=np.exp(lr);minrho=min(minrho,rho);maxrho=max(maxrho,rho)
        th=phys(raw)+winding*x
        y=cy+rho*anti(np.sin(th))
        err=rho*abs(np.mean(np.exp(1j*th)));maxclose=max(maxclose,err)
        above=y.min()-high;below=low-y.max()
        if y.min()-oldmax[0]>pair[0]:pair=(y.min()-oldmax[0],oldmax[1],t)
        if oldmin[0]-y.max()>pair[0]:pair=(oldmin[0]-y.max(),oldmin[1],t)
        if y.max()<oldmax[0]:oldmax=(y.max(),t)
        if y.min()>oldmin[0]:oldmin=(y.min(),t)
        if y.min()-oldgraph[0]>graphpair[0]:graphpair=(y.min()-oldgraph[0],oldgraph[1],t)
        if np.cos(th).min()>0 and y.max()<oldgraph[0]:oldgraph=(y.max(),t)
        if above>best[0]:best=(above,t,real,rho)
        if below>bestdown[0]:bestdown=(below,real)
        if verbose and (not traces or t>traces[-1][0]*1.1+.001): traces.append([t,real,above,below,rho,cy])
    out=dict(initialwidth=high-low,initialclose=err0,maxclose=maxclose,best=best,below=bestdown,pair=pair,graphpair=graphpair,
                steps=steps,T=t,real=real,minrho=minrho,maxrho=maxrho,finalwidth=np.ptp(y),trace=traces)
    if positions:out.update(finalx=rho*anti(np.cos(th)),finaly=y,initialupper=high)
    return out

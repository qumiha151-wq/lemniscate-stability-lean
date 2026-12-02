"""Advance both Cartesian position coordinates. No tangent-angle state or separate mean reconstruction."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
import json,argparse,math
from pathlib import Path
import sys
import numpy as np
from scipy.interpolate import CubicSpline
here=Path(__file__).resolve().parent

def initialize(geo,n,nfine=65536):
    m=geo['modes'];D=geo['den'];sc=geo['scale']
    c=np.asarray(geo['coef'])/D
    v=np.zeros((2,nfine//2+1),complex)
    v[:,1:m+1]=(c[:,0]-1j*c[:,1])*nfine/2*sc
    vel=np.fft.irfft(v,n=nfine);sp=np.linalg.norm(vel,axis=0)
    dx=2*np.pi/nfine;s=np.r_[0,np.cumsum(.5*dx*(sp+np.roll(sp,-1)))]
    ih=np.arange(nfine//2+1)*1j;ih[0]=1
    pos=np.fft.irfft(v/ih,n=nfine);pos=pos[0]+1j*pos[1]
    z=CubicSpline(s,np.r_[pos,pos[0]],bc_type='periodic')(s[-1]*np.arange(n)/n)
    return z,s[-1]/(2*np.pi)

def replay(geom,tau,n,factor,observe=None,initial_state=None):
    z,scale=initialize(geom,n) if initial_state is None else initial_state
    k=np.fft.fftfreq(n,1/n)/scale
    keep=abs(k)*scale<n/3;ik=1j*k;inv=np.zeros(n,complex);inv[1:]=keep[1:]/ik[1:]
    linear=-k**4; weights={}
    def coeff(h):
        if h not in weights:
            v=h*linear
            r=v[:,None]+np.exp(1j*np.pi*(np.arange(36)+.5)/36);er=np.exp(r)
            avg=lambda a:h*np.mean(a,axis=1).real*keep
            weights[h]=(np.exp(v)*keep,np.exp(v/2)*keep,avg(np.expm1(r/2)/r),
                 avg((-4-r+er*(4-3*r+r**2))/r**3),2*avg((2+r+er*(-2+r))/r**3),avg((-4-3*r-r**2+er*(4-r))/r**3))
        return weights[h]
    def evaluate(a):
        dz,ddz=np.fft.ifft(np.r_[a[None,:]*ik,a[None,:]*ik**2],axis=1)
        sp=abs(dz);v=(ddz/dz).imag;vx=np.fft.ifft(ik*keep*np.fft.fft(v)).real
        mix=np.fft.ifft(inv*np.fft.fft(vx**2-.5*v**4)).real
        correction=-1.5*v*v*ddz+(mix-4*v*vx)*dz
        return np.fft.fft(correction)*keep,np.mean(sp)**4,max(abs(v))**4+max(abs(vx))**2,float(np.ptp(sp)/sp.mean())
    a=np.fft.fft(z)*keep;t=0.;clk=0.;top=z.imag.max();bottom=z.imag.min();best=(-math.inf,0.);steps=0;metric=0.
    if observe is not None:observe(0.,0.,z)
    while t<tau*(1-2e-15):
        f1,c1,peak,d=evaluate(a);metric=max(d,metric)
        if not np.isfinite(peak) or steps>40000:raise RuntimeError('unresolved position solution')
        h=min(tau-t,2**math.floor(math.log2(min(.09,factor/(1+peak)))))
        if h<1e-11:raise RuntimeError('unresolved timestep')
        e,eh,q,A,B,C=coeff(h);a2=eh*a+q*f1;f2,c2,_,_=evaluate(a2)
        a3=eh*a+q*f2;f3,c3,_,_=evaluate(a3);a4=eh*a2+q*(2*f3-f1);f4,c4,_,_=evaluate(a4)
        a=e*a+A*f1+B*(f2+f3)+C*f4;clk+=h*(c1+2*c2+2*c3+c4)/6;t+=h;steps+=1
        curve=np.fft.ifft(a);y=curve.imag;g=max(min(y)-top,bottom-max(y))
        if observe is not None:observe(t,float(clk),curve)
        if g>best[0]:best=(float(g),clk)
        top=min(top,max(y));bottom=max(bottom,min(y))
    z1=np.fft.ifft(a);g=float(z1.imag.min()-z.imag.max())
    # Spatial check for the numerical trigonometric interpolants. Every minimum
    # and maximum has zero first derivative, so the interpolation term is quadratic.
    def height_bounds(ys):
        m=max(32768,8*n);sp=np.fft.rfft(ys)/n
        if n%2==0:sp[-1]*=.5
        dense=np.zeros(m//2+1,complex);dense[:len(sp)]=m*sp
        u=np.fft.irfft(dense,n=m)
        curv=2*np.sum(abs(sp)*np.arange(len(sp))**2)
        miss=float(curv*np.pi**2/(2*m**2))
        return float(min(u)),float(max(u)),miss
    b0=height_bounds(z.imag);b1=height_bounds(z1.imag)
    return dict(n=n,step_control=factor,scale=scale,steps=steps,end_normalized=t,end_physical=float(clk),
                initial_height=float(np.ptp(z.imag)),terminal_gap=g,best_pair=best,maximum_relative_speed_spread=metric,
                above_fraction=float(np.mean(z1.imag>max(z.imag))),
                dense_terminal_gap=b1[0]-b0[1],spatial_interpolant_error=b1[2]+b0[2],
                initial_sample_max=b0[1],initial_interpolant_error=b0[2],
                terminal_sample_min=b1[0],terminal_interpolant_error=b1[2])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('src');p.add_argument('out');p.add_argument('--sizes',nargs='+',type=int,default=[1024,1536,2048])
    p.add_argument('--factor',type=float,default=.065);a=p.parse_args()
    geom=json.loads((here/(a.src+'.curve.json')).read_text());rec=json.loads((here/(a.src+'.json')).read_text());rows=[]
    for n in a.sizes:
        z=replay(geom,rec['physical_scaled_target'],n,a.factor);rows.append(z)
        (here/(a.out+'.json')).write_text(json.dumps(rows,indent=2));print(z,flush=True)

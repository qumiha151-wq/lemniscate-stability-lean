"""Floating-point search result only. No interval bounds on evolution error.

Run with Python 3 and NumPy. Integrate the equation for the two position
coordinates in normalized time with a fourth-order exponential integrator.
The spatial interpolation error below concerns the computed polynomial
only. This is independent of the angular integrator used in the search.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
import json,math
from pathlib import Path
import numpy as np
here=Path(__file__).resolve().parent


# q(x) = sum Re(z[j] exp(i (2j+1) x)); first sine is set by closure.
seed = [[0,8246], [22,2957], [-81,1846], [-45,1328], [-168,1146], 
        [68,853], [255,722], [808,1292], [429,455], [272,770], 
        [163,544], [2214,594], [-261,95], [-228,762], [-906,183], 
        [1227,-2869], [-166,-1294], [1397,-615], [1059,488], [-242,-2210], 
        [-282,-192], [617,-987], [1006,-333], [-1212,-628], [-427,-105], 
        [-358,-898], [243,-887]]
tau = 1 / 1024

def data():
    coeff=np.array(seed) @ np.array([1.,1j]) / 4096
    x=np.arange(32768)*(2*np.pi/32768)
    base=np.real(sum(c*np.exp(1j*(2*j+1)*x) for j,c in enumerate(coeff) if j))
    s=np.sin(x)
    a=coeff[0].imag
    for _ in range(5):
        q=base-a*s
        a-=np.mean(np.cos(q))/np.mean(s*np.sin(q))
    coeff[0]=1j*a
    return coeff

def initialize(geo,n,nfine=65536):
    a=np.zeros(nfine//2+1,complex)
    a[1:2*len(geo):2]=np.asarray(geo)*nfine/2
    q=np.fft.irfft(a)
    tan=1j*np.exp(1j*q)
    s=np.fft.fft(tan)/nfine
    assert abs(s[0])<1.e-11
    f=np.fft.fftfreq(nfine,1/nfine)*1j
    s[0]=0;f[0]=1
    x=s/f
    return np.fft.ifft(n*np.r_[x[:n//2],x[-n//2:]]),1.0

def replay(geom,tau,n,factor,observe=None):
    z,scale=initialize(geom,n);k=np.fft.fftfreq(n,1/n)/scale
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
        if h<1e-17:raise RuntimeError('unresolved timestep')
        e,eh,q,A,B,C=coeff(h);a2=eh*a+q*f1;f2,c2,_,_=evaluate(a2)
        a3=eh*a+q*f2;f3,c3,_,_=evaluate(a3);a4=eh*a2+q*(2*f3-f1);f4,c4,_,_=evaluate(a4)
        a=e*a+A*f1+B*(f2+f3)+C*f4;clk+=h*(c1+2*c2+2*c3+c4)/6;t+=h;steps+=1
        curve=np.fft.ifft(a);y=curve.imag;g=max(min(y)-top,bottom-max(y))
        if observe is not None:observe(t,float(clk),curve)
        if g>best[0]:best=(float(g),float(clk))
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
    return dict(n=n,step_control=factor,scale=scale,steps=steps,end_normalized=t,end_physical=float(clk),physical_time_scale_8=float(clk*8**4),terminal_radius_scale_8=float(8*np.mean(abs(np.fft.ifft(ik*a)))),
                initial_height=float(np.ptp(z.imag)),terminal_gap=g,best_pair=best,maximum_relative_speed_spread=metric,
                above_fraction=float(np.mean(z1.imag>max(z.imag))),
                dense_terminal_gap=b1[0]-b0[1],spatial_interpolant_error=b1[2]+b0[2],
                initial_sample_max=b0[1],initial_interpolant_error=b0[2],
                terminal_sample_min=b1[0],terminal_interpolant_error=b1[2])

if __name__=="__main__":
    z=data()
    result=dict(first_sine_parameter=float(z[0].imag), tau=tau,
                status="numerical only; no rigorous evolution error bound", runs=[])
    for n,h in [(1024,.15),(2048,.08),(4096,.04),(4096,.02)]:
        w=replay(z,tau,n,h)
        result["runs"].append(w)
        print(n,h,w['dense_terminal_gap'],w['maximum_relative_speed_spread'],w['physical_time_scale_8'],flush=True)
        (here/"direct_example.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")

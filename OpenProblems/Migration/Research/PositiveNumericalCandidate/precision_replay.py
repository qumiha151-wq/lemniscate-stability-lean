"""High-order arclength initialization of the angle from an exactly closed Cartesian Fourier input."""
import argparse
import json
from pathlib import Path
from hashlib import sha256
from cartesian_replay import np, here, CubicSpline
from angle_forward import runclosed

def labels(geo,n,dense=32768):
    m=geo["modes"]; ds=2*np.pi/dense
    spec=np.zeros((2,dense//2+1),dtype=complex)
    for i,(a,b) in enumerate(geo["coef"]):
        spec[i,1:m+1]=(np.array(a)-1j*np.array(b))*(dense/(2*geo["den"]))
    tx,ty=np.fft.irfft(spec,n=dense)
    speed=np.hypot(tx,ty);arc=np.r_[0,np.cumsum(ds/2*(speed+np.roll(speed,-1)))]
    scale=geo["scale"]*arc[-1]/(2*np.pi)
    alpha=np.unwrap(np.r_[np.arctan2(ty,tx),np.arctan2(ty[0],tx[0])])
    wind=round((alpha[-1]-alpha[0])/(2*np.pi))
    th=np.interp(arc[-1]*np.arange(n)/n,arc,alpha)
    return th,wind,scale

def precision_labels(geo, n, dense=131072):
    modes=geo['modes'];D=geo['den']
    cf=np.asarray(geo['coef'])/D
    ft=np.zeros((2,dense//2+1),complex)
    ft[:,1:modes+1]=dense/2*(cf[:,0]-1j*cf[:,1])
    xy=np.fft.irfft(ft,n=dense,axis=1)
    v=xy[0]+1j*xy[1];speed=abs(v)
    first=np.fft.rfft(speed);mu=first[0].real/dense
    first[0]=0
    first[1:]/=1j*np.arange(1,len(first))
    integral=np.fft.irfft(first,n=dense)
    x=2*np.pi*np.arange(dense)/dense
    s=np.r_[mu*x+integral-integral[0],2*np.pi*mu]
    a=np.unwrap(np.angle(np.r_[v,v[0]]))
    w=round((a[-1]-a[0])/(2*np.pi))
    b=a-w*s/mu
    b[-1]=b[0]
    nodes=2*np.pi*np.arange(n)/n
    angle=CubicSpline(s,b,bc_type='periodic')(mu*nodes)+w*nodes
    return angle,w,mu*geo['scale']

def run(geo,tau,n,fac):
    a,w,sc=precision_labels(geo,n)
    old,wold,scold=labels(geo,n)
    z=runclosed(a,tau/sc**4,fac,winding=w,positions=True)
    return dict(n=n,step=fac,physical_time=z['real']*sc**4,steps=z['steps'],arclength_factor=sc,
                initial_label_difference=float(np.max(abs(a-old))),scale_difference=float(sc-scold),
                period_discrepancy=z['maxclose']*2*np.pi*sc,initial_top=z['initialupper']*sc,
                end_gap=float((min(z['finaly'])-z['initialupper'])*sc),best_gap=float(z['pair'][0]*sc),
                selected_pseudotimes=[float(q*sc**4) for q in z['pair'][1:]])
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source');parser.add_argument('out');parser.add_argument('--cases',nargs='+',required=True)
    args=parser.parse_args();f=here/(args.source+'.curve.json');g=json.loads(f.read_bytes())
    target=json.loads((here/(args.source+'.json')).read_text())['physical_scaled_target']
    rows=[]
    for config in args.cases:
        n,h=config.split(',');row=run(g,target,int(n),float(h));rows.append(row)
        (here/(args.out+'.json')).write_text(json.dumps(dict(sha256=sha256(f.read_bytes()).hexdigest(),target=target,data=rows),indent=2))
        print(row,flush=True)


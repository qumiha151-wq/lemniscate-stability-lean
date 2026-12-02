"""Two independent PDE formulations from a certified equiarclength initial angle centre."""
import argparse,json
from hashlib import sha256
from cartesian_replay import np,here,replay as cart
from precision_replay import runclosed
def labels(seed,n):
    k=seed['degree'];D=seed['denominator'];spec=np.zeros(n//2+1,complex)
    spec[0]=n*seed['constant']/D
    spec[1:k+1]=.5*n*(np.array(seed['cosine'])-1j*np.array(seed['sine']))/D
    c=seed['closure'];Dc=c['center_denominator']
    for (trig,m),a in zip(seed['correction_basis'],c['center_numerators']):
        v=a/Dc
        spec[m]+=.5*n*v*(1 if trig=='cos' else -1j)
    return np.fft.irfft(spec,n=n)
def cart_start(seed,n):
    N=131072;sc=seed['initial_arclength_scale'];angle=labels(seed,N);v=sc*np.exp(1j*angle);four=np.fft.fft(v)/N
    k=np.fft.fftfreq(N,1/N);k[0]=1;four/=1j*k;four[0]=0
    red=np.r_[four[:n//2],four[-n//2:]];z=np.fft.ifft(red)*n
    return z,sc
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('out');p.add_argument('--cases',nargs='+',required=True)
    args=p.parse_args();f=here/(args.source+'.angle.json');seed=json.loads(f.read_bytes());T=seed['pseudotime'];sc=seed['initial_arclength_scale'];rows=[]
    for case in args.cases:
        kind,nn,ff=case.split(',');n=int(nn);factor=float(ff)
        if kind=='angular':
            z=runclosed(labels(seed,n),T/(sc**4),factor,positions=True)
            res=dict(n=n,step=factor,pseudotime=z['T']*sc**4,physical_time=z['real']*sc**4,
                     terminal_gap=float(sc*(min(z['finaly'])-z['initialupper'])),closure_scale_max=z['maxclose']*sc*2*np.pi)
        elif kind=='cartesian':
            res=cart(None,T,n,factor,initial_state=cart_start(seed,n))
        else:raise ValueError(kind)
        rows.append(dict(kind=kind,result=res));(here/(args.out+'.json')).write_text(json.dumps(dict(input_sha256=sha256(f.read_bytes()).hexdigest(),runs=rows),indent=2))
        print(kind,n,res.get('dense_terminal_gap',res['terminal_gap']),flush=True)


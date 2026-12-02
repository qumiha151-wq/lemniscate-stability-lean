"""Track all vertical wells of a numerical Cartesian trajectory near a fixed target time."""
import argparse
import json
from hashlib import sha256
from cartesian_replay import np, replay, here
def upsample(z,m):
    n=len(z);old=np.fft.fft(z)/n;new=np.zeros(m,complex)
    new[:n//2]=old[:n//2];new[-(n//2-1):]=old[n//2+1:]
    new[n//2]=new[-n//2]=old[n//2]/2
    return np.fft.ifft(new)*m

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('source')
    ap.add_argument('out')
    ap.add_argument('--n', type=int, default=6144)
    ap.add_argument('--step', type=float, default=.03)
    ap.add_argument('--window', type=float, default=.1)
    args = ap.parse_args()
    path = here/(args.source+'.curve.json')
    g = json.loads(path.read_bytes())
    T = json.loads((here/(args.source+'.json')).read_bytes())['physical_scaled_target']
    target_window = (T*(1-args.window), T*(1+args.window))
    dense_n = 8*args.n
    data = []
    def capture(t, physical_time, z):
        if t == 0.:
            capture.H = float(upsample(z,dense_n).imag.max())
        elif target_window[0] <= t <= target_window[1]+1e-13:
            y = upsample(z,dense_n).imag
            ids = np.flatnonzero((y <= np.roll(y,1)) & (y < np.roll(y,-1)))
            data.append(dict(pseudotime=t,physical_time=physical_time,
                             minimum=float(y.min()),vertical_gap=float(y.min()-capture.H),
                             wells=[(j/dense_n,float(y[j])) for j in ids]))
    result=replay(g,target_window[1],args.n,args.step,observe=capture)
    output=dict(input_sha256=sha256(path.read_bytes()).hexdigest(),n=args.n,step=args.step,
                dense_n=dense_n,original_material_zero_constant=True,target=T,
                initial_dense_max=capture.H,end=result,profile=data,
                best=max(data,key=lambda r:r['vertical_gap']))
    (here/(args.out+'.json')).write_text(json.dumps(output,indent=2))
    print(args.n,len(data),output['best'],flush=True)


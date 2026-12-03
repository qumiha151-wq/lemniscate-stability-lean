"""Regenerate an exact dyadic witness at each fixed scheduled root using the proposal solver."""
from riccati_slab import here,np,json,candidate
import argparse

def rebuild(stop):
    m=json.loads((here/'cheb_adapt.json').read_bytes());raw=np.load(here/'cheb_adapt.npz')
    schedule=json.loads((here/'riccati_schedule.json').read_bytes());D=m['spatial_scale']
    folder=here/'riccati_path_witnesses';folder.mkdir(exist_ok=True)
    dest=here/'riccati_path.json';rows=json.loads(dest.read_bytes())['rows'] if dest.exists() else []
    for i in range(len(rows),min(stop,227)):
        n,denom,degree,wden=schedule[i]
        A=(raw['r'+str(i)]+1j*raw['i'+str(i)])/D
        W=candidate(A,n/denom,degree,.025)
        if W is None:raise ValueError('Riccati proposal failed for interval '+str(i))
        np.savez_compressed(folder/('s%03d.npz'%i),R=np.rint(W.real*wden).astype('int64'),I=np.rint(W.imag*wden).astype('int64'))
        rows.append(dict(i=i,root_num=n,root_den=denom,degree=degree,witness_den=wden,spatial_degree=W.shape[2]-1))
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(dict(source='cheb_adapt',rows=rows,complete=len(rows)==227)));tmp.replace(dest)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--stop',default=227,type=int)
    a=p.parse_args();rebuild(a.stop)

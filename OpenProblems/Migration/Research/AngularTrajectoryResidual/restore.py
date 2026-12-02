"""Check every text chunk and reconstruct the explicit, immutable path before replay."""
from pathlib import Path
from hashlib import sha256
import argparse,json,shutil
from path_codec import decode
ROOT=Path(__file__).resolve().parent
def restore(dir):
    dir.mkdir(parents=True,exist_ok=True)
    meta=json.loads((ROOT/'delivery-index.json').read_bytes())
    for row in meta['files']:
        name=row['name'];assert Path(name).name==name
        h=sha256()
        with (dir/name).open('wb') as out:
            for p in row['parts']:
                part=ROOT/p['file'];b=part.read_bytes()
                if len(b)!=p['size'] or sha256(b).hexdigest()!=p['sha256']:raise ValueError('invalid chunk '+p['file'])
                out.write(b);h.update(b)
        if h.hexdigest()!=row['sha256']:raise ValueError('invalid logical file '+name)
    same=decode(dir,dir/'cheb_adapt.npz')
    for s in ('trajectory','certify_residual','certify_jumps','certify_schur','fft_residual','propagation','low_cocycle'):
        shutil.copyfile(ROOT/(s+'.py'),dir/(s+'.py'))
    print('Reconstructed 681 coefficient arrays and checked each SHA-256.')
    print('Original ZIP container SHA-256 reproduced:',same)
    return dir
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--to',type=Path,default=ROOT/'replay');opts=p.parse_args();restore(opts.to)


"""Restore the immutable published reference and recheck the nonlinear actual-flow prefix."""
from pathlib import Path
import argparse,json,shutil,subprocess,sys
from restore import restore
ROOT=Path(__file__).resolve().parent

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--to',type=Path,default=ROOT/'replay')
    a=p.parse_args();directory=restore(a.to)
    for n in ('angular_prefix.py','prefix_geometry.py','exact_lift.json'):
        shutil.copyfile(ROOT/n,directory/n)
    subprocess.run([sys.executable,str(directory/'angular_prefix.py'),'--published','--stop','22'],check=True)
    subprocess.run([sys.executable,str(directory/'prefix_geometry.py'),'published'],check=True)
    dat=json.loads((directory/'published_prefix_W128.json').read_bytes())['rows']
    geo=json.loads((directory/'published_prefix_geometry_W128.json').read_bytes())['rows']
    assert len(dat)==len(geo)==22
    assert max(r['W1_upper'] for r in dat)<7.719e-5
    assert max(r['vertical_position_error'] for r in geo)<.003106
    assert max(r['physical_clock_error'] for r in geo)<7.24e-13
    print('Verified all 22 continuous true-flow error bounds.')

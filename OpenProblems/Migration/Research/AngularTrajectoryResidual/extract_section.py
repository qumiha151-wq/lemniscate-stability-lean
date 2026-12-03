"""Save the exact terminal angular Fourier section and its comparison inputs."""
from pathlib import Path
import hashlib
import json
import argparse
from fractions import Fraction as F
import numpy as np

here=Path(__file__).resolve().parent
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('radau',type=Path,help='Unpacked full Radau reference directory')
args.add_argument('--old-lift',type=Path,default=here/'exact_lift.json',help='Published integrated Chebyshev height record')
args.add_argument('--output',type=Path,default=here/'terminal_section.json')
opt=args.parse_args()
data=opt.radau
names=['radau_tight_slabs/s226.npz','transport_complete.json','geometric_load.json','cheb_adapt.npz']
def read(name):
    return json.loads((data/name).read_bytes())
def rat(value):
    q=F(value)
    return [q.numerator,q.denominator]
z=np.load(data/names[0])['right1']
s=np.load(data/'cheb_adapt.npz')['s226']
old_center=sum((F.from_float(float(v)) for v in s[:,1]),F(0))
tr=read('transport_complete.json')['rows'][-1]
geo=read('geometric_load.json')
lift=json.loads(opt.old_lift.read_bytes())
fields=['log_scale_difference','center_diff','angular_L2_difference','exact_new_rho_lower','exact_new_rho_upper']
inputs={k:rat(tr[k]) for k in fields}
inputs.update(terminal_reference_closure=rat(geo['rows'][-1]['g_upper']),
    old_center_polynomial=rat(old_center),old_center_error=rat(F(lift['center_error_upper'],lift['output_scale'])),
    old_min_lower=rat(F(lift['angular_path_terminal_min_lower'],lift['output_scale'])),
    old_min_upper=rat(F(lift['angular_path_terminal_min_upper'],lift['output_scale'])),
    initial_max_upper=rat(F(221498412084,10**12)))
out={'inputs':inputs,'fourier':[ [rat(float(v.real)),rat(float(v.imag))] for v in z ],
    'source_sha256':{**{n:hashlib.sha256((data/n).read_bytes()).hexdigest() for n in names},
                     'exact_lift.json':hashlib.sha256(opt.old_lift.read_bytes()).hexdigest()},
    'frozen_replay_zip_sha256':'8593f1b007e5f9f4f693f1c2b6c3302fb87c095bc433270d7ada024e3e91eabc'}
opt.output.write_bytes((json.dumps(out,separators=(',',':'))+'\n').encode())

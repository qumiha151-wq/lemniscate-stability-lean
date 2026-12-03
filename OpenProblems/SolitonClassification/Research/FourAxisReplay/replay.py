"""Generate and validate source digests for all physical shooting proofs.

Run this script next to layout.py and source_hashes.json in the repository.
Pass --install only to populate the classification project with the regenerated
arithmetic leaves, ready for an independent Lake check.
"""
import argparse, hashlib, json, os, subprocess, sys
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--install',action='store_true')
    args=p.parse_args()
    source=Path(__file__).resolve().parent
    out=args.output.resolve()
    if out.exists() and any(out.iterdir()):
        p.error('Choose an empty directory for generated files.')
    out.mkdir(parents=True,exist_ok=True)
    env={**os.environ,'FOUR_AXIS_OUTPUT':str(out)}
    def run(script,*arguments):
        subprocess.run([sys.executable,str(source/script),*arguments],cwd=out,env=env,check=True)
    for i,power in enumerate((30,32,35,36)):
        run('more_tapes.py',str(i),'--exp',str(power),'--dump')
    for script in ('root_bounds.py','mesh_blocks.py','derive_profiles.py','axis_assembly.py','assembly_blocks.py'):
        run(script)
    expected=json.loads((source/'source_hashes.json').read_bytes())
    sources={f.name:f for folder in (out,out/'four_mesh') for f in folder.glob('*.lean')}
    assert sources.keys()==expected.keys()
    payload={k:v.read_bytes().replace(b'\r\n',b'\n') for k,v in sources.items()}
    for name,data in payload.items():
        assert hashlib.sha256(data).hexdigest()==expected[name],name
    print(f'{len(payload)} exact Lean sources reproduced.',flush=True)
    if args.install:
        from packed_leaf import Replay
        packed_replay = Replay(source, out)
        destination=source.parents[1]/'SolitonClassification'
        if not (destination/'AxisJointSteps.lean').is_file():p.error('Classification project not found.')
        for name,data in payload.items():
            file=destination/name
            if not file.is_file():
                continue
            actual = file.read_bytes().replace(b'\r\n', b'\n')
            if actual == data:
                continue
            if name.startswith('AxisMesh') and 'Wide' in name:
                old_step = b'Joint.single tick_ok ' + b' '.join([b'(by decide +kernel)'] * 6)
                shared_step = b'Joint.fused tick_ok ' + b' '.join([b'(by decide +kernel)'] * 4)
                shared = data.replace(b'import SolitonClassification.AxisJointSteps', b'import SolitonClassification.AxisSharedSeries').replace(old_step, shared_step)
                if old_step in data and actual == shared:
                    continue
            if actual.startswith(b'import SolitonClassification.AxisPackedPhysical\n') and name.startswith('AxisMesh'):
                packed = packed_replay.convert(file.stem, data.decode()).encode()
                if actual == packed:
                    continue
            p.error(f'Existing module differs: {file}')
        for name,data in payload.items():
            file=destination/name
            if not file.exists():file.write_bytes(data)
        print('Run lake build SolitonClassification.AxisClosedExpander0 from the classification project; use suffixes 1, 2 and 3 for the other shots.')

if __name__=='__main__':main()

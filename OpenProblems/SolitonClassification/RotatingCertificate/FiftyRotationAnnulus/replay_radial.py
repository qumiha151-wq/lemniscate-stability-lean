"""Replay both radial grids without modifying any published file."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__ or sys.flags.optimize:
    raise SystemExit("Use ordinary Python with enabled assertions.")
here=Path(__file__).resolve().parent
seed=here.parent/"RationalRotationFifty"
if not seed.is_dir():
    seed=here.parent/"rational_rotating_51_50"
sys.path.insert(0,str(seed))
import replay as base_replay
from flint import __version__ as flint_version


def main():
    parser=argparse.ArgumentParser()
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--scalar",action="store_true",help="skip the variation recurrence")
    mode.add_argument("--saved",action="store_true",help="use the archived radial grids")
    args=parser.parse_args()
    if sys.version_info[:2]!=(3,12) or flint_version!="0.9.0":
        raise SystemExit("Use Python 3.12 and python-flint==0.9.0.")
    final=json.loads((here/"radial_certificate.json").read_bytes())
    root=json.loads((seed/"certificate.json").read_bytes())
    with TemporaryDirectory() as folder:
        work=Path(folder)/"FiftyRotationAnnulus"
        previous=work.parent/"RationalRotationFifty"
        shared=work.parent/"classification_odd_branch_interval"
        for directory in (work,previous,shared):
            directory.mkdir()
        (previous/"certificate.json").write_bytes(base_replay.recover_bytes(seed/"certificate.json",final["profile_certificate_sha256"]))
        for name,digest in root["files"].items():
            (previous/name).write_bytes(base_replay.recover_bytes(seed/name,digest))
        kernel="validated_metric_shoot.py"
        (shared/kernel).write_bytes(base_replay.recover_bytes(seed.parent/shared.name/kernel,root["kernel_sha256"]))
        for name in ("radial_grid.py","verify_radial.py"):
            (work/name).write_bytes(base_replay.recover_bytes(here/name,final["input_sha256"][name]))
        env=dict(os.environ)
        env["PYTHONPATH"]=os.pathsep.join([p for p in sys.path if Path(p,"flint").is_dir()]+[env.get("PYTHONPATH","")])
        def run(name,*argv):
            subprocess.run([sys.executable,str(work/name),*argv],cwd=work,env=env,check=True)
        if args.saved:
            for name in ("radial_plus.json","radial_minus.json"):
                (work/name).write_bytes(base_replay.recover_bytes(here/name,final["input_sha256"][name]))
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                extra=[] if args.scalar else ["--full"]
                jobs=[pool.submit(run,"radial_grid.py",sign,*extra) for sign in ("1","-1")]
                for job in jobs:
                    job.result()
        run("verify_radial.py")
        result=json.loads((work/"radial_certificate.json").read_bytes())
        for key in ("inner_radius","outer_radius","support_index","centre_winding_at_base","signed_tangent_turn_at_base","physical_blocks_at_base"):
            assert result[key]==final[key]
        print("Passed true radius bounds, support degree and physical centre winding.")


if __name__ == "__main__":
    main()

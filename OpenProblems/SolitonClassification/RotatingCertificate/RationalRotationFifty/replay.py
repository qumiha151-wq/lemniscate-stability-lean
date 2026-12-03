"""Replay the rational-angle calculation and check the inputs of the Lean theorem."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__ or sys.flags.optimize:
    raise SystemExit("Use ordinary Python with enabled assertions.")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]/"pydeps"))
import flint
from flint import arb,ctx


def recover_bytes(path, target):
    original = path.read_bytes()
    lf = original.replace(b"\r\n",b"\n")
    for data in (original,lf,lf.replace(b"\n",b"\r\n")):
        if hashlib.sha256(data).hexdigest() == target:
            return data
    raise RuntimeError(f"{path.name} does not match its archived SHA-256.")


def lean_boxes(work):
    ctx.dps = 85
    name = "RationalRotationFiftyPencil.lean"
    lean = here.parents[1]/"SolitonClassification"/name
    if not lean.is_file():
        lean = here/name
    doc = lean.read_text(encoding="utf-8")
    a,k = re.search(r"def ball \(x : ℚ\) : RationalBall := ⟨x,(\d+)/10\^(\d+)⟩",doc).groups()
    radius = arb(a)/10**int(k)
    hyper = json.loads((work/"hyperbolic.json").read_bytes())
    for side,err in zip(("plus","minus"),hyper["inflations"]):
        body = doc.split("def "+side+" : Four ℚ := ")[1].split("\n\n")[0]
        nums = re.findall(r"\((-?\d+):ℚ\)/10\^14",body)
        assert len(nums) == 16
        matrix = json.loads((work/(side+".json")).read_bytes())["matrix"]
        for i in range(4):
            for j in range(4):
                assert abs(arb(matrix[i][j])-arb(nums[4*i+j])/10**14)+arb(err) < radius


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--saved",action="store_true",help="use the archived two signed grids")
    args = parser.parse_args()
    if sys.version_info[:2] != (3,12) or flint.__version__ != "0.9.0":
        raise SystemExit("Use Python 3.12 and python-flint==0.9.0.")
    cert = json.loads((here/"certificate.json").read_bytes())
    with TemporaryDirectory() as directory:
        wd = Path(directory)/"RationalRotationFifty"
        shared = wd.parent/"classification_odd_branch_interval"
        wd.mkdir()
        shared.mkdir()
        kernel = here.parent/shared.name/"validated_metric_shoot.py"
        (shared/kernel.name).write_bytes(recover_bytes(kernel,cert["kernel_sha256"]))
        for name in ["frozen.json","trajectory.py","verify.py"]:
            (wd/name).write_bytes(recover_bytes(here/name,cert["files"][name]))
        shutil.copyfile(here/"local.py",wd/"local.py")
        env = dict(os.environ)
        env["PYTHONPATH"] = os.pathsep.join([p for p in sys.path if Path(p,"flint").is_dir()]+[env.get("PYTHONPATH","")])

        def run(name,*args):
            subprocess.run([sys.executable,str(wd/name),*args],cwd=wd,env=env,check=True)

        if args.saved:
            for name in ["plus.json","minus.json"]:
                (wd/name).write_bytes(recover_bytes(here/name,cert["files"][name]))
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                jobs = [pool.submit(run,"trajectory.py",s) for s in ("1","-1")]
                for job in jobs:
                    job.result()
        run("verify.py")
        run("local.py")
        lean_boxes(wd)
        print("Passed root, primitive return, angle variation, transverse spectrum and rational Lean inputs.")


if __name__ == "__main__":
    main()

"""Exhaust the compact centered-return rectangle at arbitrary normalized pitch."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def run(program: Path, task: tuple) -> dict:
    v0, v1, b0, b1, cells, count, central = task
    args = [str(x) for x in (v0, v1, b0, b1, 34)] + (["local"] if central else [])
    result = subprocess.run([str(program), *args], check=True, capture_output=True, text=True)
    line = (
        f"v=[{v0},{v1}]/1024 b=[{b0},{b1}]/1024 "
        f"leaves={cells} tested={count} unresolved=0"
    )
    if result.stdout.strip() != line:
        raise RuntimeError(f"Unexpected result for {args}: {result.stdout}")
    return {"arguments": args, "accepted": cells, "output": line}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default=shutil.which("clang") or shutil.which("gcc") or "cc")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--receipt", type=Path)
    opts = parser.parse_args()
    here = Path(__file__).resolve().parent
    v = (0,1100,1144,21504)
    b = (-22528,-8,8,22528)
    counts = ((1197,31,691), (108,256,96), (3522,98,5241))
    tasks = [(v[i],v[i+1],b[j],b[j+1],counts[i][j],2*counts[i][j]-1,i==j==1)
             for i in range(3) for j in range(3)]
    source = here / "rotation.c"
    dependencies = [here / "enclose.c", source]
    result = dict(compiler=Path(opts.cc).name,
                  sources={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in dependencies},
                  accepted=sum(t[4] for t in tasks), unresolved=0, builds=[])
    with tempfile.TemporaryDirectory() as directory:
        target = Path(directory) / "verify.exe"
        for mode in ("-O3", "-O1"):
            subprocess.run([opts.cc, mode, "-ftrapv", str(source), "-o", str(target)], check=True)
            with ThreadPoolExecutor(max_workers=opts.jobs) as workers:
                results = list(workers.map(lambda t:run(target,t),tasks))
            result["builds"].append(dict(flags=[mode,"-ftrapv"],runs=results))
    output = json.dumps(result, indent=2)+"\n"
    if opts.receipt:
        opts.receipt.write_bytes(output.encode("utf8"))
    print("Verified",result["accepted"],"parameter cells with both compiler settings.")


if __name__ == "__main__":
    main()

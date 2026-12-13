"""Rebuild the scalar tables and compare their bytes with the checked files.

Only standard Python is required. With --archive the original data hashes,
seams, energy, distances, knots and control points are recomputed as well.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent


def run(script, *args):
    subprocess.run([sys.executable, "-B", str(here/("scalar_"+script+".py")),
                    *map(str,args)],check=True,stdout=subprocess.PIPE)


def same(actual, expected):
    if actual.read_bytes() != expected.read_bytes():
        raise ValueError("Byte mismatch: " + expected.name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project",type=Path,default=here.parents[2])
    p.add_argument("--lean",type=Path,help="different directory for staged .lean sources")
    p.add_argument("--archive",type=Path)
    a = p.parse_args()
    lean = a.lean or a.project/"Migration"
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        run("moments","--order",12,"--out",path/"scalar_moments.json")
        same(path/"scalar_moments.json",here/"scalar_moments.json")
        run("tables","--out",path)
        for name in ["ScalarModels.lean","ScalarTotals.lean"]:
            same(path/name,lean/name)
        distance = json.loads((here/"scalar_distance.json").read_bytes())
        energy = json.loads((here/"scalar_energy.json").read_bytes())
        assert len(distance["rows"]) == len(energy["rows"]) == 454
        assert len(distance["templates"]) == 8
        assert all(50*d <= (9 << 140) and 0 <= j < 8 for j,d in distance["rows"])
        assert all(r[0] <= (1606 << 140) for r in energy["rows"])
        print("8 Taylor bounds and 454 energy/distance rows reproduced. Lean table bytes match.")
        if not a.archive:
            print("Original Radau data not requested. No original archive checks performed.")
            return
        args = ["--project",a.project,"--archive",a.archive]
        for script in ("audit","energy","distance"):
            name = "scalar_"+script+".json"
            run(script,*args,"--out",path/name)
            same(path/name,here/name)
        name = "ScalarInitialData.lean"
        run("initial",*args,"--out",path/name)
        same(path/name,lean/name)
        run("cubics","--archive",a.archive,"--check",lean/"ScalarTable.lean")
        print("Full data replay matched. Differential inequalities, sources and orbit tests are outside this replay.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()

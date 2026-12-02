"""Replay the two spatial logarithmic-rate and two time-window certificates."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from initial_mass import verify as verify_mass
from verify_rate import run as verify_rate


def main():
    here=Path(__file__).resolve().parent
    with TemporaryDirectory() as temporary:
        for name in ("free_zero2","free_zero3"):
            curve=(here if name=="free_zero2" else here.parent/"PositiveNumericalCandidate")/(name+".curve.json")
            matrix=here/(name+".matrix.json")
            output=Path(temporary)/(name+".json")
            assert verify_rate(curve,matrix,output)==json.loads((here/(name+".matrix.verified.json")).read_bytes())
            assert verify_mass(curve,output=output)==json.loads((here/(name+"_mass.json")).read_bytes())
    print("Both initial logarithmic rates and all eight time windows verified.")


if __name__=="__main__":
    main()

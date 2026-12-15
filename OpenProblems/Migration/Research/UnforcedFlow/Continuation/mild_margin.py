"""Conditional numerical inputs to the short-window theorem.

The input hashes are checked with the previous integer transcript.
No assertion in this program establishes that a reference function has
the supplied suprema. We use the record U as an upper bound for the
unperturbed drift, and assume that the launch differs from the stated
reference third jet by at most 1e-7 on the local scale. Explicitly
include the opposite side of a shared endpoint. Indices are forward.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from runpy import run_path


def run(elementary, lean):
    orig = run_path(str(elementary/"check_tube.py"))
    _, _, caps, _, _, mesh, _ = orig["load"]()
    flux = run_path(str(Path(__file__).with_name("flux_budget.py")))
    E, _, ts, knots = flux["tables"](lean)
    assert knots == mesh["knots"] and ts == mesh["time_scale"]
    g = orig["guard"]
    assert g == Q(1000001, 10**6)
    duration, rows = [Q(0)], []
    for i, c in enumerate(caps["rows"]):
        lower = 8*(1+(min(E[i])-Q(1,100))/4)**4
        upper = 8/(1-(max(E[i])+Q(1,100))/4)**4
        assert Q(15,2) <= lower <= upper <= 15
        k = i//2
        duration.append(duration[-1]+lower**4 * Q(knots[k+1]-knots[k], 2*ts))
        v, w, j = [x*g for x in c["reference"]]
        r = c["root"]
        assert 1 <= r <= 300
        rows.append([r,v,w,j,c["U"]*g])
    assert len(rows) == 454

    def window(n):
        maxima = {}
        count = 0
        for i, (r,*_) in enumerate(rows):
            for l in range(min(453,i+1),-1,-1):
                if l<i and duration[i]-duration[l+1] > (Q(16,n)/r)**4:
                    break
                K,v,w,j,U = rows[l]
                z = K/r
                count += 1
                for name, value, cap in [
                    ("ratio",z,Q(5,4)), ("first",z*v,Q(19,10)),
                    ("second",z**2*w,Q(19,10)), ("third",z**3*j,3),
                    ("drift",z**3*U,20), ("launch",z**3*(j+Q(1,10**7)),3)]:
                    assert value <= cap, (i,l,name)
                    maxima[name] = max(maxima.get(name, (Q(-1),0,0)), (value,i,l))
        return dict(denominator=n, candidate_pairs=count,
            maxima={name:dict(upper=orig["decimal"](x, True, 13),target=i,earlier=l)
                    for name,(x,i,l) in maxima.items()})

    terms = (Q(41,50)*160**2/40000, Q(7,5)*3, Q(73,100)*64*4/160)
    assert sum(terms) == Q(58928,10000) < Q(59,10) < 6
    return dict(scope="Rational implications only, conditional on reference and launch bounds.",
        order="forward, zero-based. Earlier includes the adjacent later panel at a seam.",
        hashes=orig["FILES"], half_panels=len(rows), terms=[str(x) for x in terms],
        sum=str(sum(terms)), short=window(160), enlarged_for_comparison=window(9))


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    here = Path(__file__).resolve().parent
    project = here.parents[2] / "outputs" / "open-problems" / "Migration"
    if here.parent.name == "UnforcedFlow":
        project = here.parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elementary",type=Path,default=project/"Research"/"UnforcedFlow"/"Elementary")
    parser.add_argument("--lean",type=Path,default=project/"Migration")
    args = parser.parse_args()
    print(json.dumps(run(args.elementary,args.lean),indent=2))


if __name__ == "__main__":
    main()

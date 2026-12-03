"""Independently replay all scalar comparison integrals using Arb and exact event times."""
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import json
import argparse

here = Path(__file__).resolve().parent
from flint import arb, ctx

ctx.prec = 128
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--inputs", type=Path, required=True, help="Rebuilt or extracted full certificate directory")
args.add_argument("--out", type=Path, default=Path("independent_full_tube.json"))
options = args.parse_args()
inputs = options.inputs
names = ("correct_early_geometry", "jacobi_smoothing", "reduced_tube", "curvature_caps",
         "cheb_adapt", "riccati_certified", "radau_tight")

def real(r):
    return arb(r.numerator) / r.denominator

def read(n):
    return json.loads((inputs / (n + ".json")).read_bytes())

def main():
    geom, smooth, _, caps, mesh, ric, layout = [read(n) for n in names]
    points = [Fraction(0)]
    amplifiers = [arb(1)]
    for row in layout["rows"]:
        i = row["i"]
        rate = real(Fraction(ric["rows"][i]["root_num"], ric["rows"][i]["root_den"]))
        for part in row["sub"]:
            h = Fraction(mesh["knots"][i+1] - mesh["knots"][i], mesh["time_scale"])
            h *= Fraction(*part["end"]) - Fraction(*part["begin"])
            points.append(points[-1] + h)
            amplifiers.append(amplifiers[-1] * (arb(1005)/1000 * rate**4 * real(h)).exp())
    assert len(geom["rows"]) == len(smooth["rows"]) == len(caps["rows"]) == len(points) - 1 == 454
    inverse_radii = [arb(1002)/1000/arb(z["rho_low"]) for z in geom["rows"]]
    physical_sum = arb(0)
    maxima = [arb(0)] * 3
    outcomes = []
    for i, (g, s, c) in enumerate(zip(geom["rows"], smooth["rows"], caps["rows"])):
        assert (g["i"],g["j"]) == (s["i"],s["j"]) == (c["i"], c["j"]) == divmod(i, 2)
        assert g["g"] < 1e-9 and g["scalar_log_difference"] < 1e-6
        assert max(g["normalized_curvature_difference"]) < 1e-5
        root = real(Fraction(ric["rows"][g["i"]]["root_num"], ric["rows"][g["i"]]["root_den"]))
        assert root == arb(c["root"])
        inv = max([arb(s["rho_inverse_upper"])] + inverse_radii[s["past"]:i+1])
        physical_sum += arb(g["weighted_source_integral"]) / amplifiers[i]
        physical = physical_sum * amplifiers[i+1]
        norm = inv.sqrt() * physical
        window = arb(s["scaled_window"]) / root**4 / (arb(1) + arb(1)/10**8)
        totals = []
        for k in range(4):
            a = arb(2*k+1)/8
            recent = arb(0)
            for j in range(i, -1, -1):
                distance = max(Fraction(0), points[i] - points[j+1])
                gap = real(distance)
                if gap*(arb(99)/100) > window*(1+arb(1)/10**5):
                    break
                width = real(points[j+1] - points[j])
                cost = width**(1-a) / (1-a)
                if distance:
                    cost = min(cost.upper(), (width/gap**a).upper())
                recent += cost * arb(geom["rows"][j]["weighted_source_sup"]) / amplifiers[j]
            totals.append(arb(s["C"][k]) * (norm/window**a +
                inv.sqrt()*amplifiers[i+1]*recent/(arb(99)/100)**a))
        v, w = arb(c["V"]), arb(c["W"])
        # The pointwise cap also controls the spatial L2 norm. This independently
        # avoids reliance on the tighter mean-square reference used in the main replay.
        length = inv * root * v * norm
        drift = 4 * arb.pi() * length
        ev, ew, ej = map(arb, g["normalized_curvature_difference"])
        wr = arb(c["reference"][1]) + ew
        jr = arb(c["reference"][2]) + ej
        a0 = ev + v*length + inv*(totals[2]+(root*v)**2*totals[0])/root + wr*root*drift
        a1 = ew + 2*w*length + inv*(totals[3]+3*v*w*root**3*totals[0]+(v*root)**2*totals[1])/root**2 + jr*root*drift
        rates = [a0/arb(c["curvature_box"][0]), a1/arb(c["curvature_box"][1]), length*1000]
        assert all(rate < 1 for rate in rates), (i, list(map(str,rates)))
        maxima = [max(m.upper(), v.upper()) for m, v in zip(maxima, rates)]
        outcomes.append(dict(index=i, curvature_fraction_upper=str(rates[0].upper()),
            gradient_fraction_upper=str(rates[1].upper()), length_fraction_upper=str(rates[2].upper())))
    result = dict(rows=len(outcomes), physical_path_length_unnormalized=str((physical*(2*arb.pi()).sqrt()).upper()),
                  displacement_upper=str(totals[0].upper()), maxima=list(map(str,maxima)), trajectory=outcomes,
                  input_sha256={n:sha256((inputs/(n+".json")).read_bytes()).hexdigest() for n in names})
    options.out.write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["rows"],result["physical_path_length_unnormalized"],result["displacement_upper"],result["maxima"])
if __name__ == "__main__":
    main()

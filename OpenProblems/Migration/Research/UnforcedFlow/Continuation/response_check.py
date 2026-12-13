"""Replay the three numerical hypotheses in the exponential height comparison.

Run from anywhere with Python 3. The default layout is
UnforcedFlow/Continuation/response_check.py and UnforcedFlow/Elementary/.
Only the Python standard library is needed. The script writes no files.

The original seven-table checker runs first, with all its assertions enabled.
Only its exact rational inputs and arithmetic helpers are used in the replay.
The output distinguishes checked arithmetic from external geometric hypotheses.
This is not a Lean certificate for those hypotheses.
"""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from runpy import run_path


def upper(x, digits=18):
    """Return a finite decimal rational rounded towards positive infinity."""
    assert x >= 0
    unit = 10**digits
    num = -((-x.numerator * unit) // x.denominator)
    assert x <= F(num, unit)
    a, b = divmod(num, unit)
    return f"{a}.{b:0{digits}d}"


def replay(elementary):
    if not __debug__:
        raise RuntimeError("Run Python without -O so all assertions are checked.")
    # Do not patch or copy the implementation of the upstream assertions.
    upstream = run_path(str(elementary / "check_tube.py"))
    outcome = upstream["check"]()
    assert outcome["count"] == 454
    saved = elementary / "result.json"
    if saved.is_file():
        assert outcome == json.loads(saved.read_bytes())
    src, geo, caps, _, roots, mesh, _ = upstream["load"]()
    guard, small = upstream["guard"], upstream["small"]
    up, root, exp_upper = (upstream[k] for k in ("up", "root", "exp_upper"))
    assert guard == F(1000001, 1000000) and small == F(1, 10**10)
    tau_hi = F(44, 7)  # 2*pi < 44/7
    g_cap = F(1, 10**9)
    mass = F(8 * 31, 10**34)
    path = F(0)
    source_energy, tangent_caps = [], []

    for i in range(454):
        j, side = divmod(i, 2)
        row = src["rows"][j]["sub"][side]
        shape, box, rate = geo["rows"][i], caps["rows"][i], roots["rows"][j]
        assert (shape["i"], shape["j"]) == (box["i"], box["j"]) == (j, side)
        h = F(mesh["knots"][j+1] - mesh["knots"][j], 2 * mesh["time_scale"])
        r = F(rate["root_num"], rate["root_den"])
        lo, hi = shape["rho_low"] / guard, shape["rho_high"] * guard
        angular = guard * row["angular_rms"]
        assert 0 < lo < hi and h > 0 and r > 0 and angular > 0
        # This uses the integrated whole-angle residual, not the old band
        # estimate stored as shape["g"]. The two bounds need not coincide.
        mass += hi * angular
        G = up(mass / lo)
        assert 0 <= G < g_cap and 0 <= shape["g"] * guard < g_cap
        tangent_caps.append(G)

        # The raw cap includes the old metric allowance. The derivative
        # change of the second angle layer is included in the nonnegative
        # sum in corrected_geometry.py, in units r, r^2 and r^3.
        assert min(box["reference"]) >= 0
        diffs = shape["normalized_curvature_difference"]
        assert min(diffs) >= 0 and guard * max(diffs) < small
        v, w, j3 = [(guard*x + small)*r**n for n, x in enumerate(box["reference"], 1)]

        # For each corrected launch Y_x=rho*(T-g), |g|<=g_cap.
        # Set a=|T-g| and b=1-g.T. Then ds=rho*a dx and
        # curvature = theta_x*b/(rho*a^3). Integrate over a full period.
        energy = tau_hi * v**2 * (1+g_cap)**2 / (lo * (1-g_cap)**5)
        source_energy.append(energy)

        # Same integrated load and physical L2(ds/(2*pi)) recurrence
        # as in Elementary/check_tube.py. No supremum displacement enters.
        primitive = 16 * (w*w + v**4/2)
        closing = h*G*(7*j3 + 16*v*w + 12*v**3 + F(102, 100)*(primitive + v*w))
        load = up(hi*root(hi*(1+G))*(angular + closing))
        growth = exp_upper(F(1005, 1000)*h*r**4)
        path = up(growth*(path + load))

    assert upper(max(tangent_caps), 26) == outcome["maxima_curvature_gradient_loglength_G_eps"][3]
    # The source at the last time is the terminal reference. The entire
    # family consists of ordinary free flows restarted from all sources.
    L0 = tau_hi * hi * (1+g_cap)
    E = max(source_energy)
    K = root(E)
    D = root(tau_hi) * path
    assert L0 <= 60 and E <= 400**2 and K <= 400 and D <= F(1, 200000)

    # Use exactly the conservative constants in HeightWeightThreshold.lean.
    # The inequality exp(240) >= 49**5 follows from exp(48) >= 1+48.
    alpha, Q, Kcap = 320000, 600, 400
    assert F(alpha, 2) + Kcap**2 <= Q**2
    assert 60 * Q**2 < 49**5 and 48*5 == 240
    coeff = alpha*Q + Kcap*Q**2
    limit = F(1, 200000)
    penalty = (240 + coeff*limit) / alpha
    assert penalty == F(6, 1000)
    initial_hi = F(221511600508519392, 10**18)
    ref_lo = F(232167860969107647, 10**18)
    assert F(9, 40) - ref_lo <= -F(7, 1000)
    assert initial_hi < F(9, 40)
    assert -F(7, 1000) + penalty == -F(1, 1000)
    return {
        "scope": "Exact rational downstream replay of supplied upper and lower bounds. Not a Lean proof.",
        "checked": {
            "elementary_assertions_passed": True,
            "matched_archived_result": saved.is_file(),
            "half_slabs": outcome["count"],
            "input_sha256": upstream["FILES"],
            "upper_decimal_convention": "All upper decimals are rationals rounded upwards.",
            "max_abs_mean_tangent_upper": upper(max(tangent_caps), 26),
            "max_guarded_legacy_g_upper": upper(max(q["g"] for q in geo["rows"])*guard, 26),
            "uniform_abs_mean_tangent_cap": "1/1000000000",
        },
        "conditional_bounds": {
            "L0": {
                "source": "Final half-slab rho_high with guard, times (44/7)*(1+g_cap).",
                "upper": upper(L0),
                "threshold": "60",
                "requires": "The terminal corrected reference has Y_x=rho*(T-g), with the stated metric enclosure.",
            },
            "K": {
                "source": "Maximum over all launch rows of (44/7)*v^2*(1+g_cap)^2/(rho_low*(1-g_cap)^5), with guarded rho_low and corrected angle derivative cap v.",
                "peak_half_slab_zero_based": source_energy.index(E),
                "integral_curvature_squared_upper": upper(E),
                "upper": upper(K),
                "threshold": "400",
                "requires": "The source angle and metric enclosures hold throughout each half-slab. Every restarted free flow has nonincreasing integral of squared curvature.",
            },
            "D": {
                "source": "P_0=0, P_(i+1)=up(exp_upper(1.005*h_i*r_i^4)*(P_i+load_i)), in L2(ds/(2*pi)). Multiply P_454 by an upper bound for sqrt(2*pi).",
                "physical_path_normalized_upper": upper(path, 24),
                "physical_path_unnormalized_upper": upper(D, 24),
                "threshold": "1/200000",
                "requires": "The normal source, moving observation time, Jacobi growth and curvature tube comparisons apply to all restarts. D is the parameter integral of the physical L2(ds) norm, not a pointwise or uniform displacement.",
            },
        },
        "conditional_height_test": {
            "requires": "The endpoint enclosures, the hypotheses on each family and the moment comparisons at every join must hold for the same physical solutions. The height coordinate is 9/40 minus the original height.",
            "alpha": alpha,
            "Q": Q,
            "coefficient": coeff,
            "log_term_numerator_upper": "240",
            "penalty_upper": upper(penalty),
            "initial_max_upper": str(initial_hi),
            "reference_min_lower": str(ref_lo),
            "target_reflected_upper_strict": "-1/1000",
            "separating_line": "9/40",
        },
        "external_inputs": "No spatial convolutions, endpoint positions, evolution, or continuum estimates are recertified by this script. See UnforcedTube.md and Elementary/ElementaryTube.md.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parents[1] / "Elementary"
    parser.add_argument("--elementary", type=Path, default=default,
                        help="Directory containing check_tube.py and seven.zip.b64")
    print(json.dumps(replay(parser.parse_args().elementary.resolve()), indent=2))

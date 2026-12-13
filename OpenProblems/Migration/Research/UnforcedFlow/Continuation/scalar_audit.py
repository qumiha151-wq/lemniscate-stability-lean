"""Exact endpoint audit for the two-layer Radau reference. Python 3 standard library.

Use --archive for the folder holding both *_slabs directories, --project for
the Migration project containing Migration/ and Research/, and --out FILE.
The output contains no machine-dependent paths. No files are extracted.
This is a source/data comparison, not a proof of a time evolution or error bound.
"""
import argparse
import ast
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
from itertools import zip_longest
import json
from math import isfinite, prod
from pathlib import Path
import re
from runpy import run_path
import struct
from zipfile import ZipFile


LAYERS = ("radau_tight_slabs", "correct_early_slabs")
NUM = Q.from_float
ZERO = (Q(0), Q(0))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def load_lean(project):
    """Parse exactly the syntax used by the current Lean table and angle."""
    core = project / "Migration"
    text = (core / "ConcreteAngle.lean").read_text(encoding="utf8")
    compact = "".join(text.split())
    assert "abbrevMode:=ℕ×ℤ×ℤ" in compact
    assert ("defseries(modes:ListMode)(x:ℝ):ℝ:="
            "(modes.mapfunm=>(m.2.1:ℝ)*Real.cos(m.1*x)+(m.2.2:ℝ)*Real.sin(m.1*x)).sum") in compact
    raw = compact.split("defraw(modes:ListMode)(x:ℝ):ℝ:=")[1].split("theoremraw_smooth")[0]
    match = re.fullmatch(
        r"\((\d+)\+seriesmodesx\)/(\d+)\+\((\d+)/(\d+)\)\*Real\.sinx"
        r"\+\((\d+)/(\d+)\)\*Real\.cos\(24\*x\)", raw)
    assert match
    const, base, s1, d1, c24, d24 = map(int, match.groups())
    table = (core / "ConcreteAngleTable.lean").read_text(encoding="utf8")
    parts = {name: ast.literal_eval("[" + body + "]") for name, body in re.findall(
        r"private def (modes\d+to\d+) : List Mode := \[([^]]+)\]", table)}
    names = re.search(r"def referenceModes : List Mode := \[([^]]+)\]\.flatten", table)[1]
    modes = [row for name in names.split(",") for row in parts[name.strip()]]
    assert [row[0] for row in modes] == list(range(1, 501))
    assert all(type(x) is int for row in modes for x in row)
    coeff = [(Q(const, base), Q(0))]
    for j, a, b in modes:
        real, imag = Q(a, 2*base), -Q(b, 2*base)
        if j == 1:
            imag -= Q(s1, 2*d1)
        if j == 24:
            real += Q(c24, 2*d24)
        coeff.append((real, imag))
    return coeff, (Q(s1, d1), Q(c24, d24)), modes, const, base


def read_npy(z, name, dtype, shape):
    raw = z.read(name + ".npy")
    assert raw[:8] == b"\x93NUMPY\x01\x00"
    n = int.from_bytes(raw[8:10], "little")
    header = ast.literal_eval(raw[10:10+n].decode("ascii"))
    assert header == {"descr": dtype, "fortran_order": False, "shape": shape}
    out = raw[10+n:]
    assert len(out) == prod(shape) * {"<c16": 16, "<f8": 8}[dtype]
    return out


def check_basis(p):
    """An exact linear identity for every possible component of this degree.

    The independent coordinates are left, right and tail[0:p-1]. Testing
    twice every basis vector makes the two half-sums integer operations.
    """
    for j in range(p+1):
        left, right, *tail = [2 * (k == j) for k in range(p+1)]
        c0 = (left + right)//2 - sum(tail[::2])
        c1 = (right - left)//2 - sum(tail[1::2])
        c = [c0, c1] + tail
        assert sum(c[::2]) - sum(c[1::2]) == left
        assert sum(c) == right


def polynomials(z, prefix, side, degree, size):
    """Read a full angular or scalar polynomial as finite binary64 data."""
    scalar = bool(prefix)
    dtype, width = ("<f8", 1) if scalar else ("<c16", 2)
    result = []
    for key in ("left", "right", "tail"):
        shape = (degree - 1, size) if key == "tail" else (size,)
        buf = read_npy(z, prefix + key + str(side), dtype, shape)
        # Comparisons are exact on finite binary64. Neither signed zero
        # nor zero padding constitutes an endpoint jump.
        assert all(isfinite(v) for (v,) in struct.iter_unpack("<d", buf))
        if not scalar:
            assert all(struct.unpack_from("<d", buf, k + 8)[0] == 0
                       for k in range(0, len(buf), width * size * 8))
        result.append(buf)
    return result


def join(a, b):
    """Exact comparison of zero-extended components, treating +0 and -0 equally."""
    if a != b:
        for x, y in zip_longest(struct.iter_unpack("<d", a), struct.iter_unpack("<d", b),
                                fillvalue=(0.0,)):
            assert x == y, (x, y, NUM(x[0]) - NUM(y[0]))


def pair_coeff(endpoints):
    """Sum only after converting both layers separately to exact rationals."""
    out = []
    arrays = [struct.iter_unpack("<dd", z) for z in endpoints]
    for (a, b), (c, d) in zip_longest(*arrays, fillvalue=(0.0, 0.0)):
        out.append((NUM(a) + NUM(c), NUM(b) + NUM(d)))
    return out


def scalar_deriv(triple, h):
    """Native forward derivative at the left end, using T_n'(-1)."""
    rows = [[tuple(map(NUM, x)) for x in struct.iter_unpack("<ddd", z)] for z in triple]
    (left,), (right,), tail = rows
    assert left == (0, 0, 0)
    out = []
    for a, b, *t in zip(left, right, *tail):
        c1 = (b-a)/2 - sum(t[1::2])
        out.append(2*(c1 + sum((-1)**(j+1)*(j+2)**2*x for j, x in enumerate(t)))/h)
    return out


def log_rate_at_zero(q):
    """Exact -mean(theta_xx^2 - theta_x^4/2) by integer convolution."""
    d = max(x.denominator for pair in q for x in pair)
    assert all(d % x.denominator == 0 for pair in q for x in pair)
    one = [(int(x*d), int(y*d)) for x, y in q]
    coeff = [(x, -y) for x, y in one[:0:-1]] + one
    n = len(q) - 1
    v = [(-k*y, k*x) for k, (x, y) in enumerate(coeff, -n)]
    w2 = sum(k**4*(x*x+y*y) for k, (x, y) in enumerate(coeff, -n))
    re = [0]*(4*n+1)
    im = [0]*(4*n+1)
    for j, (a, b) in enumerate(v):
        for k, (c, e) in enumerate(v, j):
            re[k] += a*c-b*e
            im[k] += a*e+b*c
    v4 = sum(x*x+y*y for x, y in zip(re, im))
    return Q(v4, 2*d**4) - Q(w2, d**2)


def audit(archive, project):
    if not __debug__:
        raise RuntimeError("Run without -O to keep all assertions active.")
    area = project / "Research" / "UnforcedFlow"
    witness = area / "Continuation" / "factor_witness.json"
    record = json.loads(witness.read_bytes())
    tables = run_path(str(area / "Elementary" / "check_tube.py"))
    src, _, _, _, _, mesh, rad = tables["load"]()
    for name in ("radau_tight", "cheb_adapt"):
        assert digest(archive / (name + ".json")) == tables["FILES"][name]
    assert len(src["rows"]) == len(rad["rows"]) == 227
    assert len(mesh["knots"]) == 228 and mesh["knots"][0] == 0
    assert mesh["time_scale"] > 0
    assert all(a < b for a, b in zip(mesh["knots"], mesh["knots"][1:]))
    corr = json.loads((archive / "correct_early.json").read_bytes())
    degrees = (rad["degree"], corr["degree"])
    assert degrees == (12, 16)
    for p in degrees:
        check_basis(p)
    first = [None, None]
    prev = [None, None, None]
    njoins = [0, 0, 0]
    resized = [0, 0, 0]
    nfiles = 0
    seq = sha256()
    for j, source in enumerate(src["rows"]):
        a, b = rad["rows"][j], corr["rows"][j]
        assert source["i"] == a["i"] == b["i"] == j
        assert a["count"] == len(source["sub"]) == len(a["sub"]) == 2
        for layer, tag in enumerate(("high_sha256", "low_sha256")):
            raw = (archive / LAYERS[layer] / f"s{j:03d}.npz").read_bytes()
            assert sha256(raw).hexdigest() == source[tag]
            seq.update(bytes.fromhex(source[tag]))
            nfiles += 1
            with ZipFile(BytesIO(raw)) as z:
                expected = {pre+k+str(side)+".npy" for pre in ([""] if layer else ["","scalar_"])
                            for k in ("left","right","tail") for side in range(2)}
                assert set(z.namelist()) == expected and len(z.namelist()) == len(expected)
                for side in range(2):
                    m = a["sub"][side]
                    assert Q(*m["begin"]) == Q(side, 2) and Q(*m["end"]) == Q(side+1, 2)
                    assert source["sub"][side]["p"] == max(degrees)
                    assert source["sub"][side]["K"] == max(a["K"], b["K"])
                    group = polynomials(z, "", side, degrees[layer], (a,b)[layer]["K"]+1)
                    left, right, _ = group
                    if prev[layer] is None:
                        first[layer] = left
                    else:
                        join(prev[layer], left)
                        njoins[layer] += 1
                        resized[layer] += (len(prev[layer]) != len(left))
                    prev[layer] = right
                    if layer == 0:
                        scalar = polynomials(z, "scalar_", side, degrees[layer], 3)
                        if prev[2] is None:
                            first_rate = scalar_deriv(scalar, Q(mesh["knots"][1], 2*mesh["time_scale"]))
                        else:
                            join(prev[2], scalar[0])
                            njoins[2] += 1
                        prev[2] = scalar[1]
    assert njoins == [453,453,453] and nfiles == 454
    q, correction, modes, const, base = load_lean(project)
    start, end = pair_coeff(first), pair_coeff(prev[:2])
    assert len(start) >= len(q)
    err = [(j,a-c,b-d) for j,((a,b),(c,d)) in
           enumerate(zip_longest(start,q,fillvalue=ZERO)) if (a,b) != (c,d)]
    assert not err, err[:10]
    seed = json.loads((archive / "closure500.angle.json").read_bytes())
    assert seed["constant"] == const and seed["denominator"] == base
    assert seed["cosine"] == [a for _,a,_ in modes] and seed["sine"] == [b for _,_,b in modes]
    assert seed["correction_basis"] == [["sin",1],["cos",24]]
    cl = seed["closure"]
    cdelta = [Q(v,cl["center_denominator"])-y for v,y in zip(cl["center_numerators"],correction)]
    seed_error = sum(map(abs, cdelta))
    assert 0 < seed_error and seed_error + Q(2,cl["exact_root_box_radius_denominator"]) < Q(31,10**34)
    assert len(record["archives"]) == 2
    for layer, expected in enumerate(record["archives"]):
        assert expected["path"] == LAYERS[layer]+"/s226.npz"
        assert expected["sha256"] == src["rows"][-1][("high_sha256","low_sha256")[layer]]
        assert [[a.hex(), b.hex()] for a, b in struct.iter_unpack("<dd", prev[layer])] == expected["right1"]
    angle = record["angle"]
    assert len(angle) == 129
    assert angle == [[a,-b] for a,b in reversed(angle)]
    assert len(end) == 225 and end[0][1] == 0
    mass = Q(0)
    for k,(a,b) in enumerate(end):
        c,d = angle[k+64] if k <= 64 else ZERO
        mass += (1 if k == 0 else 2)*(abs(a-Q(c,2**50)) + abs(b-Q(d,2**50)))
    assert 0 < mass <= Q(1,10**7)
    ideal = log_rate_at_zero(q)
    assert first_rate[0] != ideal and first_rate[2] != 4096
    return {
        "scope": "Exact finite data and endpoint checks. No Lean theorem or validated trajectory is claimed.",
        "verified": {
            "archive": {
                "files_hashed_against_seven_table_source": nfiles,
                "paired_hash_stream_sha256": seq.hexdigest(),
                "mesh_and_radau_match_seven_tables": True,
                "all_arrays_finite_zero_frequency_real": True,
                "time_degrees_high_low": degrees,
                "panels": 454, "matched_joins_high_low_scalar": njoins,
                "width_changes_high_low_scalar": resized,
                "join_rule": "componentwise exact equality after zero extension, ignoring signed zero"
            },
            "initial": {
                "equal_to_lean_raw": True, "positive_side_count_including_zero": len(start),
                "lean_modes": 500, "coefficient_l1_error": "0", "constant": str(q[0][0]),
                "sin1_cos24_additions": list(map(str,correction)),
                "correction_modes_one_sided": [[str(x) for x in q[i]] for i in [1,24]],
                "closure_seed_center_minus_raw_corrections": list(map(str,cdelta)),
                "closure_seed_center_l1_difference": str(seed_error),
                "center_difference_plus_two_box_radii_below_31_over_10_pow_34": True
            },
            "terminal": {
                "both_right1_match_witness_exactly": True,
                "witness_sha256": digest(witness),
                "one_sided_lengths": [len(x)//16 for x in prev[:2]],
                "full_l1_error_from_degree64_factor_angle_over_2_pow_50": str(mass),
                "l1_at_most_one_over_10_pow_7": True
            },
            "orientation": {
                "space": "z0 + 2 Re sum_{k>0} z_k exp(i k x), z_k=(cos_k-i sin_k)/2. Append pi after combining layers for the reflected curve.",
                "time": "For i=2j+side, h=(knot[j+1]-knot[j])/(2*time_scale). In forward local time v in [0,h], xi=2v/h-1. In reverse panel 453-i, xi=1-2s/h.",
                "coefficients": "sum c_m T_m(xi), c_{m+2}=tail[m], c0=(left+right)/2-sum tail[0::2], c1=(right-left)/2-sum tail[1::2]. Zero-pad and add the two layers exactly.",
                "endpoint_identity": "checked on an integer basis of all inputs at degrees 12 and 16",
                "scalar": "high layer only, ordered log(rho/8), forward vertical center displacement, forward physical time"
            },
            "stored_scalar_obstructions": {
                "initial_3_channels": [0,0,0],
                "stored_log_rate_minus_ideal_at_zero": str(first_rate[0]-ideal),
                "stored_clock_rate_minus_8_pow_4_at_zero": str(first_rate[2]-4096),
                "stored_clock_and_log_laws_exact": False
            }
        },
        "not_verified": [
            "The closure seed's nonlinear root and claimed radius are not independently proved here.",
            "The angular residual, geometric dynamics, scalar enclosures and convergence of a restarted flow are not verified.",
            "The stored scalar polynomial cannot supply the exact clock and log-radius laws. Reintegrate from the angular path. The horizontal base coordinate is not stored.",
            "Endpoint equality neither asserts derivative matching at joins nor identifies the terminal degree-64 approximation with the exact archived phase."
        ]
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--project", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    result = audit(args.archive, args.project)
    data = (json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n").encode("utf8")
    args.out.write_bytes(data)
    print(f"success, {len(data)} bytes, sha256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()

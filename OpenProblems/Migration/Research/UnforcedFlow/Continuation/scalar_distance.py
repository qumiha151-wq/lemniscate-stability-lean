"""Exact positive-mode distances to 48-mode dyadic templates.

Run with the same --archive and --project paths as scalar_audit.py and
--out scalar_distance.json. Uses only the Python standard library.
"""
import argparse
from hashlib import sha256
from io import BytesIO
import json
from math import isqrt
from pathlib import Path
from runpy import run_path
import struct
from zipfile import ZipFile

N = 48
GRID = 30
BITS = 70
DROP = 1074 - BITS
UNIT = 1 << 52
LIMIT = (9 << (2*BITS)) // 50
SAMPLES = (0,159,217,268,311,354,424,441)
WORD = struct.Struct("<Q")


def number(word):
    """Signed binary64 in integer units of 2^-1074."""
    exponent = (word >> 52) & 2047
    if exponent == 2047:
        raise ValueError("Nonfinite archive component")
    m = word & (UNIT-1)
    if exponent:
        m = (m+UNIT) << (exponent-1)
    return -m if word >> 63 else m


def values(data):
    return (number(w) for w, in WORD.iter_unpack(data))


def layer(z, side, degree, width, read):
    def data(key, shape):
        return memoryview(read(z, key+str(side), "<c16", shape))
    left = list(values(data("left", (width,))[16:]))
    right = list(values(data("right", (width,))[16:]))
    tail = data("tail", (degree-1, width))
    radius = [0] * (2*width-2)
    middle = [x+y for x,y in zip(left[:2*N], right[:2*N])]
    for j in range(degree-1):
        row = tail[16*(width*j+1):16*width*(j+1)]
        for i,x in enumerate(values(row)):
            radius[i] += 2*abs(x)
            # Twice the midpoint. T_(j+2)(0) minus its endpoint
            # interpolant equals -2 when j=0 mod 4, and 0 otherwise.
            if i < 2*N and j % 4 == 0:
                middle[i] -= 4*x
    return left, right, radius, middle


def distance_term(x,y,u,v,t):
    """Single mode, all inputs in units of 2^-1074.

    Round sqrt(max(x^2+y^2,u^2+v^2)) + t upward to units of 2^-BITS.
    The integer square root only needs the part above bit 2*DROP.
    """
    z = max(x*x+y*y,u*u+v*v)
    r = (t >> DROP) + isqrt(z >> (2*DROP))
    if (r << DROP) < t or ((r << DROP)-t)**2 < z:
        r += 1
    if ((r << DROP)-t)**2 < z:
        r += 1
    assert (r << DROP) >= t and ((r << DROP)-t)**2 >= z
    return r*r


def envelope(high, low):
    """Add endpoints across layers, retain separate absolute tails."""
    l,r,a,m = high
    u,v,b,n = low
    assert len(u) >= len(l) >= 2*N
    for i in range(len(l)):
        u[i] += l[i]
        v[i] += r[i]
        b[i] += a[i]
    shift = 1075-GRID
    candidate = [(x+y+(1 << (shift-1))) >> shift for x,y in zip(m,n)]
    base = 0
    box = []
    for i in range(0,len(u),2):
        term = u[i],u[i+1],v[i],v[i+1],b[i]+b[i+1]
        if i < 2*N:
            box.append(term)
        else:
            base += distance_term(*term)
    return candidate, (base,box)


def distance(candidate, row):
    base,box = row
    assert len(candidate) == 2*len(box) == 2*N
    for k,(x,y,u,v,t) in enumerate(box):
        a = candidate[2*k] << (1074-GRID)
        b = candidate[2*k+1] << (1074-GRID)
        base += distance_term(x-a,y-b,u-a,v-b,t)
    return base


def load(archive, project, audit):
    ref = json.loads(audit.read_bytes())["verified"]["archive"]
    assert ref["panels"] == 454 and ref["files_hashed_against_seven_table_source"] == 454
    deg = ref["time_degrees_high_low"]
    assert deg == [12,16]
    area = project / "Research" / "UnforcedFlow" / "Elementary"
    src, _, _, _, _, _, rad = run_path(str(area / "check_tube.py"))["load"]()
    npy = run_path(str(Path(__file__).with_name("scalar_audit.py")))
    assert len(src["rows"]) == len(rad["rows"]) == 227
    seq = sha256()
    templates,rows = [],[]
    for j, source in enumerate(src["rows"]):
        hi = rad["rows"][j]
        assert hi["i"] == source["i"] == j and len(source["sub"]) == 2
        pair = []
        for k, tag in enumerate(("high_sha256", "low_sha256")):
            raw = (archive / npy["LAYERS"][k] / f"s{j:03d}.npz").read_bytes()
            digest = sha256(raw).digest()
            assert digest.hex() == source[tag]
            seq.update(digest)
            sides = []
            with ZipFile(BytesIO(raw)) as z:
                for side in (0,1):
                    sub = source["sub"][side]
                    assert sub["p"] == 16 and sub["K"] >= hi["K"]
                    width = 1 + (hi["K"] if k == 0 else sub["K"])
                    sides.append(layer(z, side, deg[k], width, npy["read_npy"]))
            pair.append(sides)
        for side in (0,1):
            candidate,box = envelope(pair[0][side],pair[1][side])
            templates.append(candidate)
            rows.append(box)
    assert len(rows) == 454 and seq.hexdigest() == ref["paired_hash_stream_sha256"]
    return templates, rows, seq.hexdigest()


def cover(templates, rows):
    samples,records = list(SAMPLES),[]
    p = 0
    for i,row in enumerate(rows):
        if distance(templates[samples[p]],row) > LIMIT:
            p += 1
            assert p < len(samples),i
        d = distance(templates[samples[p]],row)
        if 50*d > 9 << (2*BITS):
            raise ArithmeticError(f"Forward panel {i} not covered, numerator {d}")
        records.append([p,d])
    return samples,records


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep all assertions active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--project", required=True, type=Path)
    parser.add_argument("--audit", type=Path, default=Path(__file__).with_name("scalar_audit.json"))
    parser.add_argument("--out", required=True, type=Path)
    a = parser.parse_args()
    templates,rows,digest = load(a.archive,a.project,a.audit)
    samples,records = cover(templates,rows)
    peak = max(r[1] for r in records)
    i = next(i for i,r in enumerate(records) if r[1] == peak)
    output = {
        "scope":"Distance between the positive-frequency angle coefficients only, on each complete half-slab.",
        "paired_hash_stream_sha256":digest,
        "matches_scalar_audit":True,
        "order":"Forward i = 2*j + side. Reverse index is 453-i. Templates and rows indexed from 0.",
        "template_format":"48 pairs [Re,Im] for modes k=1..48, divided by 2^30. All other positive modes vanish. Use conjugates for negative modes.",
        "template_constant":0,
        "template_rule":"At the specified sample midpoints combine both layers and round to nearest with ties towards positive infinity. Use each template until the first failed test.",
        "template_forward_samples":samples,
        "templates":[[[x,y] for x,y in zip(templates[s][::2],templates[s][1::2])] for s in samples],
        "bound":"Add both layers' endpoints, subtract the template, take the maximum Euclidean endpoint distance, add twice the sum of |Re|+|Im| for the tails in both layers and round up to 2^-70. Sum the squares over all k>0.",
        "columns":["template_index","squared_distance_numerator"],
        "denominator":1 << (2*BITS),
        "maximum":{"forward":i,"reverse":453-i,"numerator":peak},
        "all_le_9_over_50":True,
        "rows":records
    }
    data = (json.dumps(output, sort_keys=True, separators=(",", ":")) + "\n").encode("utf8")
    a.out.write_bytes(data)
    print(f"{len(data)} bytes, sha256 {sha256(data).hexdigest()}")
    print(f"{len(samples)} templates: {samples}")
    print("maximum",output["maximum"])


if __name__ == "__main__":
    main()

"""Exact positive-frequency arithmetic for all 454 archived half-slabs.

Run with the same --archive and --project paths as scalar_audit.py, plus
--out scalar_energy.json. By default scalar_audit.json is beside this file.
No arrays are extracted to disk. Only the Python standard library is used.
"""
import argparse
from hashlib import sha256
from io import BytesIO
from itertools import zip_longest
import json
from pathlib import Path
from runpy import run_path
import struct
from zipfile import ZipFile


BITS = 70
DROP = 1074 - BITS
HALF_UNIT = 1 << 52
MASK = HALF_UNIT - 1
PAIR = struct.Struct("<QQ")


def abs_units(bits):
    """Absolute value of a finite binary64, in integer units of 2^-1074."""
    e = (bits >> 52) & 2047
    if e == 2047:
        raise ValueError("nonfinite archive component")
    if e == 0:
        return bits & MASK
    return ((bits & MASK) + HALF_UNIT) << (e-1)


def mag(buf):
    return (abs_units(a) + abs_units(b) for a,b in PAIR.iter_unpack(buf))


def caps(z, side, degree, width, read_npy):
    """One layer. Linear interpolation costs max(endpoint magnitudes).
    Each higher Chebyshev weight is the difference of two terms bounded by one.
    """
    def fetch(key, shape):
        return read_npy(z, key+str(side), "<c16", shape)

    data = list(map(max, mag(fetch("left", (width,))), mag(fetch("right", (width,)))))
    assert len(data) == width
    raw = memoryview(fetch("tail", (degree-1, width)))
    n = PAIR.size * width
    for j in range(degree-1):
        for k,m in enumerate(mag(raw[n*j:n*(j+1)])):
            data[k] += 2*m
    return data[1:]  # k=0 is excluded from all three sums


def totals(high, low):
    energy = mass = second = 0
    for k,(a,b) in enumerate(zip_longest(high, low, fillvalue=0), 1):
        # A single upward rounding, after both layers and all tail rows.
        m = -((-(a+b)) >> DROP)
        assert (m-1) << DROP < a+b <= m << DROP
        energy += (k*m)**2
        mass += m
        second += k*k*m
    return [energy, mass, second]


def check(archive, project, audit):
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks remain active.")
    ref = json.loads(audit.read_bytes())["verified"]["archive"]
    assert ref["panels"] == 454 and ref["files_hashed_against_seven_table_source"] == 454
    degrees = ref["time_degrees_high_low"]
    assert degrees == [12,16]
    area = project / "Research" / "UnforcedFlow" / "Elementary"
    src, _, _, _, _, _, rad = run_path(str(area / "check_tube.py"))["load"]()
    parser = run_path(str(Path(__file__).with_name("scalar_audit.py")))
    assert len(src["rows"]) == len(rad["rows"]) == 227
    seq = sha256()
    rows = []
    for j, source in enumerate(src["rows"]):
        hi = rad["rows"][j]
        assert hi["i"] == source["i"] == j and len(source["sub"]) == 2
        pair = []
        for layer, tag in enumerate(("high_sha256", "low_sha256")):
            raw = (archive / parser["LAYERS"][layer] / f"s{j:03d}.npz").read_bytes()
            digest = sha256(raw).digest()
            assert digest.hex() == source[tag]
            seq.update(digest)
            sides = []
            with ZipFile(BytesIO(raw)) as z:
                for side in (0,1):
                    sub = source["sub"][side]
                    assert sub["p"] == 16 and sub["K"] >= hi["K"]
                    degree = degrees[layer]
                    width = 1 + (hi["K"] if layer == 0 else sub["K"])
                    sides.append(caps(z, side, degree, width, parser["read_npy"]))
            pair.append(sides)
        for side in (0,1):
            rows.append(totals(pair[0][side], pair[1][side]))
    assert len(rows) == 454 and seq.hexdigest() == ref["paired_hash_stream_sha256"]
    names = ["energy", "mass", "second"]
    powers = [2*BITS, BITS, BITS]
    maxima = {}
    for col, name in enumerate(names):
        top = max(row[col] for row in rows)
        index = next(i for i,row in enumerate(rows) if row[col] == top)
        maxima[name] = {"numerator":top, "denominator":1 << powers[col],
                        "forward":index, "reverse":453-index}
    meets = all(row[0] <= 25000 << (2*BITS) for row in rows)
    return {
        "scope":"Integer comparisons on supplied endpoint and Chebyshev coefficients only.",
        "paired_hash_stream_sha256":seq.hexdigest(),
        "matches_scalar_audit":True,
        "order":"i = 2*j + side in forward archive time. Reverse panel index is 453-i.",
        "m":"Ceil to grid 2^-70 after summing both layers of max(|left|_1, |right|_1) + 2 sum |tail|_1. Here |z|_1 = |Re z| + |Im z|.",
        "columns":["sum_{k>0} (k M_k)^2","sum_{k>0} M_k","sum_{k>0} k^2 M_k"],
        "denominator_powers_of_two":powers, "maxima":maxima,
        "all_energy_le_25000":meets, "rows":rows
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--project", required=True, type=Path)
    parser.add_argument("--audit", type=Path, default=Path(__file__).with_name("scalar_audit.json"))
    parser.add_argument("--out", required=True, type=Path)
    a = parser.parse_args()
    output = check(a.archive, a.project, a.audit)
    data = (json.dumps(output, sort_keys=True, separators=(",", ":")) + "\n").encode("utf8")
    a.out.write_bytes(data)
    print(f"{len(data)} bytes, sha256 {sha256(data).hexdigest()}")
    print(json.dumps(output["maxima"],sort_keys=True))
    print("all_energy_le_25000",output["all_energy_le_25000"])


if __name__ == "__main__":
    main()

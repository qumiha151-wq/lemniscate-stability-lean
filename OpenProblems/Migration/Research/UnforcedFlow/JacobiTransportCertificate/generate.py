"""Rebuild the exact Lean ledger from four hash-pinned original JSON files."""
import argparse
import base64
from decimal import Decimal
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
ORIGINAL = {
    "correct_early_geometry.json": "ff3d69ed5f73c3748fbcfea3801f1cc7698a1bf7c54beacf318d1a2202d04093",
    "riccati_certified.json": "54d45a016b5f1dda59e197d04fabb3b8b37211f4c9e424e0eef0cef9bd2a87f4",
    "cheb_adapt.json": "1faeef9783f7c08485c2e8eb2ee37680acde0abf5c4b6bb90dda7af946fe65e6",
    "radau_tight.json": "3a8fc587da3e6562291cfc8b723337be4a7d50ea564e2053b2b48f5faa5626aa",
}
SCALE = 10**40
SPLITS = 64


def check_original(name, raw):
    assert sha256(raw).hexdigest() == ORIGINAL[name], name
    return raw


def read_originals(path):
    if path:
        return {name: check_original(name, (path / name).read_bytes()) for name in ORIGINAL}
    encoded = b"".join(p.read_bytes() for p in sorted((HERE / "inputs").glob("*.b64")))
    with zipfile.ZipFile(BytesIO(base64.b64decode(encoded, validate=True))) as archive:
        assert set(archive.namelist()) == set(ORIGINAL)
        return {name: check_original(name, archive.read(name)) for name in ORIGINAL}


def pack_inputs(raws):
    packed = BytesIO()
    with zipfile.ZipFile(packed, "w") as archive:
        for name, raw in raws.items():
            archive.writestr(zipfile.ZipInfo(name), raw, compress_type=zipfile.ZIP_DEFLATED,
                             compresslevel=9)
    encoded = base64.b64encode(packed.getvalue())
    dest = HERE / "inputs"
    dest.mkdir(exist_ok=True)
    for i in range(0, len(encoded), 48000):
        (dest / f"original-{i//48000:02}.b64").write_bytes(encoded[i:i+48000])


def ceiling(q):
    return -(-q.numerator // q.denominator)


def generate(raws):
    geom, riccati, mesh, subepochs = (json.loads(raws[k], parse_float=Decimal) for k in ORIGINAL)
    knots = mesh["knots"]
    rows = []
    n = 0
    used = []
    sources = []
    assert len(riccati["rows"]) + 1 == len(knots) == len(subepochs["rows"]) + 1
    for i, (rr, subrow) in enumerate(zip(riccati["rows"], subepochs["rows"])):
        assert rr["i"] == subrow["i"] == i
        root = Q(rr["root_num"], rr["root_den"])
        width = Q(knots[i+1]-knots[i], mesh["time_scale"])
        prev = Q(0)
        for j, sub in enumerate(subrow["sub"]):
            src = geom["rows"][len(rows)]
            assert (src["i"], src["j"], sub["sub"]) == (i, j, j)
            begin, end = Q(*sub["begin"]), Q(*sub["end"])
            assert prev == begin < end <= 1
            prev = end
            h = width*(end-begin)
            u = Q(1005,1000)*h*root**4
            assert 0 < u < Q(6,25)
            value = src["weighted_source_integral"]
            load = max(Q(value), Q.from_float(float(value)))
            assert load >= 0
            ending = (Q(n, SCALE)+load) / (1-u/SPLITS)**SPLITS
            n = ceiling(SCALE*ending)
            rows.append((h.numerator, h.denominator, root.numerator, root.denominator,
                         load.numerator, load.denominator, n))
            used.append(u)
            sources.append(load)
        assert prev == 1
    assert len(rows) == len(geom["rows"]) == 454

    lines = ["import Migration.JacobiTransportArithmetic", "", "noncomputable section",
             "namespace MigrationGeometry.JacobiTransport", "",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 5000000", ""]
    groups = []
    for offset in range(0, len(rows), 24):
        group = f"block{offset//24:02}"
        lines.append(f"private def {group} : List Row := [")
        lines.append(",\n".join("  ⟨"+", ".join(map(str,row))+"⟩" for row in rows[offset:offset+24]))
        lines += ["]", ""]
        groups.append(group)
    lines += ["def certifiedRows : List Row :=", "  "+" ++ ".join(groups), "",
              "theorem certified_count : certifiedRows.length=454 := by decide +kernel", "",
              "theorem certified_all_steps : checkTrace certifiedRows 0=true := by decide +kernel", "",
              "private theorem checked_take (rs : List Row) (p k : ℕ) (hc : checkTrace rs p=true) :",
              "    checkTrace (rs.take k) p=true := by",
              "  induction rs generalizing p k with",
              "  | nil => simp [checkTrace]",
              "  | cons a rs ih =>",
              "    cases k with",
              "    | zero => rfl",
              "    | succ k =>",
              "      obtain ⟨first,tail⟩:=Bool.and_eq_true_iff.mp hc",
              "      exact Bool.and_eq_true_iff.mpr ⟨first,ih _ _ tail⟩", "",
              "/-- The rounded cumulative upper printed in every prefix also bounds the real path. -/",
              "theorem certified_prefix (x : ℕ→ℝ) (zero : x 0≤0)",
              "    (step : ∀i (hi : i<certifiedRows.length),",
              "      x (i+1)≤(x i+certifiedRows[i].load)*Real.exp certifiedRows[i].dose)",
              "    (k : ℕ) (hk : k≤certifiedRows.length) :",
              "    x k≤cap (finalUpper (certifiedRows.take k) 0) := by",
              "  have len : (certifiedRows.take k).length=k := by simp [List.length_take,Nat.min_eq_left hk]",
              "  have valid:=checked_take certifiedRows 0 k certified_all_steps",
              "  have h:=trace_sound (certifiedRows.take k) 0 valid x (by simpa [cap] using zero) (by",
              "    intro i hi",
              "    have small : i<certifiedRows.length := (lt_of_lt_of_le (len ▸ hi) hk)",
              "    simpa only [List.getElem_take] using step i small)",
              "  rwa [len] at h", "",
              "/-- Every real recurrence dominated by the 454 physical Jacobi growth estimates.",
              "The listed loads and spectral growth rates are the inputs to this theorem. -/",
              "theorem certified_terminal (x : ℕ→ℝ) (zero : x 0≤0)",
              "    (step : ∀i (hi : i<certifiedRows.length),",
              "      x (i+1)≤(x i+certifiedRows[i].load)*Real.exp certifiedRows[i].dose) :",
              f"    x 454 ≤ ({n}:ℝ)/10^40 := by",
              "  have h:=trace_sound certifiedRows 0 certified_all_steps x (by simpa [cap] using zero) step",
              "  rw [certified_count] at h",
              f"  rw [show finalUpper certifiedRows 0={n} by decide +kernel] at h",
              "  norm_num [cap,scale] at h ⊢",
              "  exact h", "",
              "end MigrationGeometry.JacobiTransport",
              "#print axioms MigrationGeometry.JacobiTransport.certified_prefix",
              "#print axioms MigrationGeometry.JacobiTransport.certified_terminal", ""]
    return ("\n".join(lines)).encode(), dict(
        intervals=len(rows), subdivision=SPLITS, scale=SCALE, upper_numerator=n,
        terminal_upper_decimal=f"{n//SCALE}.{n%SCALE:040d}",
        maximum_dose_numerator=max(used).numerator, maximum_dose_denominator=max(used).denominator,
        original_sha256=ORIGINAL)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, help="directory containing the four original JSON files")
    parser.add_argument("--pack", action="store_true", help="also store those exact files in the input archive")
    parser.add_argument("--output", type=Path, default=HERE/"JacobiTransportCertified.lean")
    parser.add_argument("--check", action="store_true", help="byte-compare the existing Lean ledger")
    args=parser.parse_args()
    originals=read_originals(args.inputs)
    if args.pack:
        pack_inputs(originals)
    lean, report=generate(originals)
    report["lean_sha256"]=sha256(lean).hexdigest()
    stats=(json.dumps(report, indent=2)+"\n").encode()
    if args.check:
        assert args.output.read_bytes()==lean
    else:
        args.output.write_bytes(lean)
    print(stats.decode(), end="")

"""Convert a canonical fixed shooting leaf to the packed coefficient proof."""
import json
import os
from pathlib import Path
import re
import sys

CERTIFICATE_MODULES = (
    "AxisPackedDigits", "AxisPackedRadius", "AxisPackedRecursion", "AxisPackedSound",
    "AxisPackedState", "AxisPackedColumn", "AxisPackedEndpoint", "AxisPackedPhysical",
)
DEC = "(by decide +kernel)"


def encoded(digits):
    size = max(abs(a) for a in digits).bit_length()
    base = 1 << (size+1)
    value = 0
    for a in reversed(digits):
        value = value*base + a
    literal = f"0x{value:x}" if value >= 0 else f"(-0x{-value:x})"
    return f"decode (2^{size}) {literal} {len(digits)}"


def encode_series(pairs):
    centers, radii = zip(*pairs)
    return f"⟨{encoded(centers)},{encoded(radii)}⟩"


def encode_rows(rows):
    return "⟨"+",".join(encode_series(series) for series in rows)+"⟩"


def witness(index, wide, data, arithmetic):
    st, sq = arithmetic.coefficients(data["steps"][index])
    encoded_rows = [(f"st{index}", "Rows", encode_rows(st)), (f"sq{index}", "Series", encode_series(sq))]
    if wide:
        encoded_rows += [(f"{name}{index}", "Rows", encode_rows(arithmetic.polcolumn(w, st, sq)))
                         for name, w in zip(("u", "z"), data["columns"][index])]
    return [f"def {name} : {kind} := {coeffs}" for name, kind, coeffs in encoded_rows]


def render(original, name, data, arithmetic):
    m = re.fullmatch(r"AxisMesh([0-3])(Center|Wide)(\d{4})", name)
    if not m:
        raise ValueError(name)
    wide = m[2] == "Wide"
    arithmetic.m.N = 20 if wide else 26
    inds = [int(v) for v in re.findall(r"^theorem cell(\d+) :", original, re.M)]
    assert inds == list(range(int(m[3]), int(m[3])+len(inds))) and inds
    original_proof = ("Joint.single tick_ok "+" ".join([DEC]*6)) if wide else "Chain.precise_center tick_ok "+DEC+" "+DEC
    assert original.count(original_proof) == len(inds)
    header = "import SolitonClassification.AxisJointSteps"
    assert original.count(header) == 1
    source = original.replace(header, "import SolitonClassification.AxisPackedPhysical\nopen ClosedSimilarity.AxisReturn.PackedDigits")
    for i in inds:
        marker = f"theorem cell{i} :"
        rows = witness(i, wide, data, arithmetic)
        source = source.replace(marker, "\n".join(rows)+"\n"+marker)
        if wide:
            proof = f"joint (H:=2^255) (A:=2^115) tick_ok {DEC} {DEC} {DEC} st{i} sq{i} u{i} z{i} {DEC} {DEC} {DEC}"
        else:
            proof = f"precise_center (H:=2^255) (A:=2^115) tick_ok {DEC} st{i} sq{i} {DEC}"
        source = source.replace(original_proof, proof, 1)
    assert original_proof not in source
    return source


class Replay:
    def __init__(self, arithmetic_directory, trace_directory):
        self.trace_directory = Path(trace_directory)
        os.environ.setdefault("FOUR_AXIS_OUTPUT", str(self.trace_directory.resolve()))
        sys.path.insert(0, str(Path(arithmetic_directory).resolve()))
        import more_tapes
        self.arithmetic = more_tapes
        self.traces = {}

    def data(self, profile, wide):
        key = profile, wide
        if key not in self.traces:
            exp = (30,32,35,36)[profile]
            path = self.trace_directory / f"profile{profile}_{exp}_{int(wide)}.json"
            self.traces[key] = json.loads(path.read_bytes())
        return self.traces[key]

    def convert(self, name, original):
        return render(original, name, self.data(int(name[8]), "Wide" in name), self.arithmetic)


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("canonical_source", type=Path)
    parser.add_argument("trace_directory", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--arithmetic-directory", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    if args.output.resolve() == args.canonical_source.resolve():
        parser.error("Choose a separate output path for the packed certificate.")
    replay = Replay(args.arithmetic_directory, args.trace_directory)
    text = replay.convert(args.canonical_source.stem, args.canonical_source.read_text("utf8"))
    args.output.parent.mkdir(exist_ok=True, parents=True)
    args.output.write_bytes(text.encode())


if __name__ == "__main__":
    main()

"""Prepare independently checked numeral candidates for the time slices of one source field."""
import argparse
import json
from pathlib import Path

import numpy as np


here = Path(__file__).resolve().parent
rounding = here.parent / "migration_source_rounding"
polynomials = here.parent / "migration_riccati_form"


def rounded_fields(real, imag, order, root, denominator, grid):
    root_num, root_den = root
    result = {}
    for raw_time, raw_space in zip(*np.nonzero((real != 0) | (imag != 0))):
        t, k = int(raw_time), int(raw_space)
        u, v = int(real[t,k]), int(imag[t,k])
        c, e = ((u,v),(-v,u),(-u,-v),(v,-u))[order % 4]
        d = (2 if t else 1) * denominator * root_num**order
        factor = grid * (root_den*k)**order
        c, e = (2*c*factor+d)//(2*d), (2*e*factor+d)//(2*d)
        if c or e:
            for j in {t,-t}:
                result[j,k] = (c,e)
                if k:
                    result[j,-k] = (c,-e)
    return result


def literal(bits, entries):
    text = " ".join(f"{index},{value}" for index, value in entries if value)
    return f'(radixInt% {bits} "{text}")'


def emit(index, kind, key):
    folders = [rounding / group for group in ("", "chunked", "bulk")]
    meta = json.loads(next((f / f"FourierSource{index:03}Inputs.json" for f in folders
                           if (f / f"FourierSource{index:03}Inputs.json").is_file())).read_bytes())
    base = polynomials / "restored"
    plan=json.loads((base/"riccati_path.json").read_bytes())["rows"][index]
    assert plan["i"]==index and [plan["root_num"],plan["root_den"]]==meta["root"]
    modes = {"v": (None, 1), "w": (None, 2), "j": (None, 3), "dc": (0, 1),
             "db": (1, 1), "da": (2, 1), "a": (2, 0), "b": (1, 0), "c": (0, 0)}
    witness, order = modes[key]
    f = 2**42
    if witness is None:
        with np.load(base / "cheb_adapt.npz") as angles:
            re, im = angles[f"r{index}"], angles[f"i{index}"]
        den, raw = json.loads((base/"cheb_adapt.json").read_bytes())["spatial_scale"], "angle"
    else:
        with np.load(base / f"riccati_path_witnesses/s{index:03}.npz") as witnesses:
            re, im = witnesses["R"][:,witness], witnesses["I"][:,witness]
        den, raw = plan["witness_den"], ("witnessC","witnessB","witnessA")[witness]
    shapes = meta["restored_array_shapes"]
    box = shapes[1:] if kind == "cross" else shapes
    t, k = (max(shape[c] for shape in box)-1 for c in (0,1))
    degree = 4 if kind=="top" else 2
    bits = 192 if kind=="top" else 128
    stride = 2*degree*k+1
    field = rounded_fields(re, im, order, meta["root"], den, f)
    name = f"FourierPacked{kind.capitalize()}{index:03}{key.capitalize()}"
    ns = f"MigrationGeometry.NormalJacobi.Rounding.Input.Source{index:03}.{kind.capitalize()}Numbers"
    lines = ["import Migration.CrossRawLiteral", f"import Migration.FourierSource{index:03}Bounds",
             "", f"namespace {ns}", "open CrossRaw", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 100000", ""]
    for j in range(t+1):
        row = sorted((k+space,value) for (time,space),value in field.items() if time==j)
        pair = [literal(bits, [(space,v[c]) for space,v in row]) for c in range(2)]
        lines.extend([f"def {key}Strip{j} : ℤ×ℤ := ({pair[0]},{pair[1]})",
                      f"theorem {key}_strip_{j} : strip {bits} {k} {j} {key}Spec {raw}={key}Strip{j} := by",
                      "  decide +kernel", ""])
    full = sorted(((t+time)*stride+k+space,value) for (time,space),value in field.items())
    pair = [literal(bits, [(pos,v[c]) for pos,v in full]) for c in range(2)]
    expr = "(0,0)"
    for j in reversed(range(t+1)):
        expr = f"add (temporal {bits} {stride} {t} {j} (strip {bits} {k} {j} {key}Spec {raw})) ({expr})"
    lines.extend([f"def {key}Number : ℤ×ℤ := ({pair[0]},{pair[1]})",
                  f"theorem {key}_number : fieldPack {bits} {stride} {t} {k} {key}Spec {raw}={key}Number := by",
                  f"  change {expr}=_", "  rw ["+",".join(f"{key}_strip_{j}" for j in range(t+1))+"]",
                  "  decide +kernel", "", f"end {ns}", f"#print axioms {ns}.{key}_number", ""])
    (here / (name+".lean")).write_bytes("\n".join(lines).encode())


def emit_equation(index, kind):
    keys={"top":["v","w","j","dc","b"],"low":["v","da","b","a"],
          "cross":["db","c","b","a"]}[kind]
    candidates=[rounding/f/f"FourierSource{index:03}Inputs.json" for f in ("","chunked","bulk")]
    shapes=json.loads(next(p for p in candidates if p.is_file()).read_bytes())["restored_array_shapes"]
    if kind=="cross":
        shapes=shapes[1:]
    t,k=[max(shape[c] for shape in shapes)-1 for c in range(2)]
    degree=4 if kind=="top" else 2
    bits=192 if kind=="top" else 128
    stride=2*degree*k+1
    depth=(2*degree*(t*stride+k)).bit_length()
    group=next(n for n in [200,176,170,164] if n<=index)
    cap=kind.capitalize()
    ns=f"MigrationGeometry.NormalJacobi.Rounding.Input.Source{index}.{cap}Numbers"
    raw={key:("angle" if key in ("v","w","j") else "witness"+key[-1].upper()) for key in keys}
    names=" ".join(key+"Number" for key in keys)
    p=" ".join(f"(p {key}Spec {raw[key]})" for key in keys)
    n={"top":"norm0","low":"norm1","cross":"normX"}[kind]
    scale={"top":"","low":"F^2*","cross":"40*F^2*"}[kind]
    code=["import Migration.FourierFastWeight",f"import Migration.FourierBatch{group}to226",
          *[f"import Migration.FourierPacked{cap}{index}{key.capitalize()}" for key in keys],
          "",f"namespace {ns}",f"open CrossRaw SourceBatch{group}to226",
          "set_option maxRecDepth 100000","set_option maxHeartbeats 0","",
          f"def candidate := {kind}Value F (place {bits} ({t}*{stride}+{k})) {names}","",
          f"theorem input_eq : source{index}.{kind}Input {bits} {stride} {t} {k}=candidate := by",
          f"  let p:=fieldPack {bits} {stride} {t} {k}",f"  change {kind}Value _ _ {p}=_",
          "  dsimp only [p]","  simp only ["+",".join(key+"_number" for key in keys)+",candidate]","",
          f"theorem exact_sum : let z:=source{index}.{kind}Input {bits} {stride} {t} {k}",
          f"    {scale}(fastNorm {bits} {depth} z.1+fastNorm {bits} {depth} z.2)=certifiedRow.{n} := by",
          "  dsimp only","  rw [input_eq]","  decide +kernel","",f"end {ns}",f"#print axioms {ns}.exact_sum",""]
    (here/f"Fourier{cap}Numeral{index}.lean").write_bytes("\n".join(code).encode())


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=int)
    cli.add_argument("kind",choices=["low","top","cross"])
    cli.add_argument("keys",nargs="+")
    cli.add_argument("--equation",action="store_true")
    args=cli.parse_args()
    for key in args.keys:
        emit(args.source,args.kind,key)
    if args.equation:
        emit_equation(args.source,args.kind)

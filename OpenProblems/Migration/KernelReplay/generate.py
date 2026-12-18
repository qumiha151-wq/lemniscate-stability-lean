"""Generate the elementary Lean instances from the original binary data.

The inputs to this program are untrusted. The resulting closed equalities
are checked by Lean. This file neither imports nor compiles any proof
from the older Native directory.
"""
from functools import lru_cache
from pathlib import Path
import re

TOTAL = 454
HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parents[0] / "Native"
WORK = HERE / ".check"
PACKED = ORIGINAL / ".replay"
STAGE = WORK / "rolling/portable"
SIDES = STAGE / "sides"


def put(p, b):
    p.parent.mkdir(parents=True, exist_ok=True)
    if not p.is_file() or p.read_bytes() != b:
        p.write_bytes(b)


def sections(prefix):
    result = {}
    for p in sorted(ORIGINAL.glob(prefix + "[0-9]*.lean")):
        parts = re.findall(r"namespace P(\d+)(.*?)end P\1", p.read_text("utf8"), re.S)
        for key, body in parts:
            if int(key) in result:
                raise ValueError(f"duplicate section {key}")
            result[int(key)] = body
    if sorted(result) != list(range(TOTAL)):
        raise ValueError(f"incomplete input for {prefix}")
    return result


@lru_cache(None)
def sizes():
    result = {}
    for i, text in sections("Part").items():
        h = re.search(r"def trial := piece ((?:\d+ ){5})rawL", text)
        b = re.search(r"def limits : Band.Limits := ⟨(\d+),(\d+),(\d+)⟩", text)
        if not h or not b:
            raise ValueError(f"missing data for {i}")
        result[i] = [*map(int, h[1].split()), *map(int, b.groups())]
    return result


def data_dir(i):
    return PACKED / f"packed/p{i:03}"


def padded(src, cell=72, width=88):
    if len(src) % cell:
        raise ValueError("incomplete complex coefficient")
    # Copy the two biased coordinates together. The rest of the lane is zero.
    out = bytearray(len(src) // cell * width)
    for j in range(cell):
        out[j::width] = src[j::cell]
    return bytes(out)


def mu(i):
    rel = f"migration_extension/explore/packed/p{i:03}/mu.bin"
    put(WORK / rel, (data_dir(i) / "mu.bin").read_bytes())
    return f'"../../{rel}"'


def trace(i):
    """Suggested values at x=0 and three nonnegative moments per row."""
    n, m, *_ = sizes()[i]
    q = (data_dir(i) / "q.bin").read_bytes()
    p = (data_dir(i) / "p.bin").read_bytes()
    bias = 1 << 287
    if len(q) != (m-1)*(n+1)*72 or len(p) != (m+1)*(n+2)*72:
        raise ValueError(f"bad dimensions in {i}")
    qs = []
    for j in range(m-1):
        row = [0]*7
        for k in range(n+1):
            start = 72*(j*(n+1)+k)
            a = int.from_bytes(q[start:start+36], "little")-bias
            b = int.from_bytes(q[start+36:start+72], "little")-bias
            freq = 2*k+1
            row[0] += 2*a
            row[1] -= 2*b*freq
            row[2] -= 2*a*freq**2
            row[3] += 2*b*freq**3
            row[4] += (abs(a)+abs(b))*freq
            row[5] += (abs(a)+abs(b))*freq**3
            row[6] += (a*a+b*b)*freq**4
        qs.append("⟨"+",".join(map(str, row))+"⟩")
    ps = []
    step = 72*(n+2)
    for j in range(m+1):
        ps.append(str(2*sum(int.from_bytes(p[r:r+36], "little")-bias
                            for r in range(step*j, step*(j+1), 72))))
    return "⟨[\n  "+",\n  ".join(qs)+"],\n  ["+",".join(ps)+"]⟩"


def rows(i):
    n, m, l, r, *_ = sizes()[i]
    out = ""
    for key, count, length in [("q", m-1, n+1), ("b", m+1, n+2),
                               ("p", m+1, n+2), ("l", 1, l), ("r", 1, r)]:
        src = (data_dir(i) / (key+".bin")).read_bytes()
        step = length*72
        if len(src) != step*count:
            raise ValueError(f"invalid input {i}, table {key}")
        for j in range(count):
            put(STAGE.parent / f"test{i}/{key}{j}.bin", padded(src[j*step:(j+1)*step]))
        if key in "qbp":
            literals = ",".join(f'wide% "../test{i}/{key}{j}.bin"' for j in range(count))
            out += f"def data{key} : List Nat := [{literals}]\n"
    return out


def certificate(i):
    n, m, l, r, d, j, h, z = sizes()[i]
    name = f"Certificate{i:03}"
    engine, tactic = ("Large", "check_high") if i < 210 else ("Producer", "check_slab")
    body = f'''module
public import Migration.Rolling.Record
import Migration.Rolling.{engine}
meta import Lean
open Migration.Rolling Migration.Rolling.Numeric
open Migration.Rolling.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option maxErrors 2
set_option pp.maxSteps 90
set_option Elab.async false

namespace Verification.C{i:03}
@[expose] public def a : Description := ⟨{n},{m},{d},⟨{l-1},wide% "../test{i}/l0.bin"⟩,
  ⟨{r-1},wide% "../test{i}/r0.bin"⟩,
  wide%{mu(i)},{j},{h},{z}⟩

@[expose] public def t : Trace := {trace(i)}

{rows(i)}
def s := a.withData (fun i => dataq[i]?.getD 0) (fun i => datab[i]?.getD 0) (fun i => datap[i]?.getD 0)
public theorem certified : a.Valid t :=
  ⟨(fun i => dataq[i]?.getD 0),(fun i => datab[i]?.getD 0),(fun i => datap[i]?.getD 0),{tactic}% s a t⟩
#print axioms certified

end Verification.C{i:03}


run_cmd do
  let env ← Lean.getEnv
  let part ← Lean.mkModuleData env .exported
  Lean.saveModuleDataParts env.mainModule #[("public-results/{name}.olean",part)]
'''
    put(STAGE / (name + ".lean"), body.encode())
    return name

@lru_cache(None)
def gates():
    text = (ORIGINAL / "Gates.lean").read_text("utf8")
    pattern = r"def E(\d+) : Assembly.Boundary := .*? 0,(-?\d+),(-?\d+)⟩"
    a = {int(i): f"({r},{z})" for i,r,z in re.findall(pattern, text)}
    if sorted(a) != list(range(TOTAL+1)):
        raise ValueError("missing levels")
    return a


def endpoint(p):
    src = p.read_bytes()
    put(SIDES / p.name, padded(src))
    return f'⟨{len(src)//72-1},wide% "sides/{p.name}"⟩'


def factor(name, spec):
    top, raw, c, shift, n = spec
    src = int(raw, 16).to_bytes(16*int(top), "little")
    put(SIDES / (name+".bin"), padded(src, 16, 44))
    return f'⟨{int(top)-1},wide% "sides/{name}.bin",{c},{shift},{n}⟩'


@lru_cache(None)
def parameters():
    out = {}
    for i, text in sections("Check").items():
        s = re.findall(r"cell (288|80) i.val (0x\w+)", text)
        a = re.findall(r"dense 14 (\d+) (0x[\da-fA-F]+),(\d+),(\d+),(\d+),383", text)
        if len(s) != 8 or len(a) != 4:
            raise ValueError(f"bad samples for {i}")
        out[i] = s, a
    return out


OPENS = """open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded
open Migration.Rolling Migration.Rolling.Numeric
open Migration.Rolling.Replay
open AngleRecovery.Parametric.AngularPiece.Discount
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 95
"""


def conditions(i):
    n, m, _, _, d, j, h, z = sizes()[i]
    left, right = [PACKED / f"ends/e{a:03}.bin" for a in (i, i+1)]
    for p, name in [(left, "l"), (right, "r")]:
        if (data_dir(i)/(name+".bin")).read_bytes() != p.read_bytes():
            raise ValueError(f"bad interface in slab {i}")
    points, walls = parameters()[i]
    a = [f"(extract {w} {int(w)-1} {s})" for w,s in points[:4]]
    b = [f"(fun i => extract {w} {int(w)-1} {s} i.val)" for w,s in points[4:]]
    g = [factor(f"g{i:03}-{k}", row) for k,row in enumerate(walls)]
    return f'''
namespace Verification.S{i:03}
def a : Description := ⟨{n},{m},{d},{endpoint(left)},{endpoint(right)},
  wide% {mu(i)},{j},{h},{z}⟩
def t : Trace := {trace(i)}


def x : Levels := {gates()[i+1]}
def y : Levels := {gates()[i]}
def j : ℕ := {453-i}
def sample : Samples := ⟨{','.join(a)}⟩
def frame : Time.Frame := ⟨{','.join(b)}⟩
def walls : Barriers := ⟨{','.join(g)}⟩
def extra : Side := ⟨walls,sample,frame⟩
def del := Assembly.error j
def k := Assembly.cap j
def eps := Assembly.quota j

end Verification.S{i:03}

namespace Verification.S{i:03}

theorem ready : a.locals t extra j x y := by decide +kernel

theorem edge (checked : a.Valid t) :
    Assembly.Edge {453-i} (boundary a.r x) (boundary a.l y) :=
  Description.edge checked ready
#print axioms edge

end Verification.S{i:03}
'''


def ranges():
    groups = [(452,453), (0,1)]
    for i,j,k in [(2,80,10), (80,160,16), (160,280,24), (280,452,35)]:
        groups.extend((l, min(l+k,j)-1) for l in range(i,j,k))
    if sorted(n for l,r in groups for n in range(l,r+1)) != list(range(TOTAL)):
        raise ValueError("incomplete partition")
    return groups


def label(l,r):
    return f"Support{l:03}_{r:03}"


def support(l,r):
    body = ("import Migration.Rolling.Boundaries\nimport Migration.Rolling.Reader\n\n" +
            OPENS + "".join(conditions(i) for i in range(l,r+1)))
    name = label(l,r)
    put(STAGE / (name+".lean"), body.encode())
    return name


def prepare_ends():
    endpoint(PACKED / "ends/error.bin")

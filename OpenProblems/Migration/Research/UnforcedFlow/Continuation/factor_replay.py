"""Rebuild the terminal certificate with integers and the Python standard library.

Use --archive PATH to check the complete original s226.npz hashes and both
right1 arrays. Use --out DIR to generate the two Lean data modules. Without
--out the generated modules must match the existing Lean files byte-for-byte.
"""
import argparse
import ast
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import struct
from zipfile import ZipFile

here = Path(__file__).resolve().parent
D = 2**50
H = 2**176


def check_archive(folder, record):
    path = folder / record["path"]
    assert sha256(path.read_bytes()).hexdigest() == record["sha256"]
    with ZipFile(path) as z:
        raw = z.read("right1.npy")
    assert raw[:8] == b"\x93NUMPY\x01\x00"
    n = int.from_bytes(raw[8:10], "little")
    head = ast.literal_eval(raw[10:10+n].decode("ascii"))
    assert head["descr"] == "<c16" and head["shape"] == (len(record["right1"]),)
    assert [[x.hex(), y.hex()] for x,y in struct.iter_unpack("<dd", raw[n+10:])] == record["right1"]


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c


def diff(x,y):
    return x[0]-y[0], x[1]-y[1]


def star(x):
    return x[0],-x[1]


def conv(x,y):
    out=[(0,0)]*(len(x)+len(y)-1)
    for j,a in enumerate(x):
        for k,b in enumerate(y):
            u,v=mul(a,b)
            r,i=out[j+k]
            out[j+k]=r+u,i+v
    return out


def mass(t):
    return sum(abs(a)+abs(b) for a,b in t)


def data(record):
    g,w,z = [[tuple(a) for a in record[key]] for key in ("angle","tangent","square")]
    assert len(g)==len(w)==len(z)==129
    assert g==list(map(star,reversed(g))) and all(v==(0,0) for v in z[:64])
    a=conv(z,list(map(star,reversed(z))))
    assert mass(a[:64]+a[-64:])==0
    a=a[64:193]
    # 2i A' - D(W - conjugate W)
    v = [diff(mul((-2*k,0),x),mul((D,0),diff(y,star(t))))
         for k,(x,y,t) in enumerate(zip(a,w,reversed(w)),-64)]
    # D W' - i G' W
    product=conv([mul((-k,0),x) for k,x in enumerate(g,-64)],w)
    dw=[(0,0)]*64 + [mul((0,D*k),x) for k,x in enumerate(w,-64)] + [(0,0)]*64
    r=list(map(diff,dw,product))
    assert a[64][0]*10**6 <= 88591*D*D
    assert mass(v)*10**7 <= 2*D*D and mass(r)*10**7 <= D*D
    assert tuple(map(sum,zip(*g)))==(935370725598350,0)
    assert tuple(map(sum,zip(*w)))==(759197520266160,831426320140589)
    # Keep the two layers separate until after conversion to exact dyadics.
    modes=[[0,0] for _ in range(225)]
    for layer in record["archives"]:
        for target, pair in zip(modes,layer["right1"]):
            for k,raw in enumerate(pair):
                val=F.from_float(float.fromhex(raw))*H
                assert val.denominator==1
                target[k]+=val.numerator
    assert modes[0][1]==0
    for k,xy in enumerate(g[64:]):
        modes[k]=diff(modes[k],mul((H//D,0),xy))
    tail=[star(p) for p in modes[:0:-1]]+modes
    assert mass(tail)*10**7 <= H
    print("Exact l1 bounds (phase, transport, vertical derivative, energy)")
    print(*map(str,[F(mass(tail),H),F(mass(r),D*D),F(mass(v),2*D*D),F(a[64][0],D*D)]))
    return dict(G=g,W=w,Z=z,A=a,V=v,R=r),dict(Tail=tail)


def table(rows,depth=0):
    if len(rows)==1:
        a,b=rows[0]
        return f"(.entry ({a}) ({b}))"
    n=len(rows)//2
    sep="\n"+" "*(depth+4) if len(rows)>2 else " "
    return f"(.join {n}"+sep+table(rows[:n],depth+1)+sep+table(rows[n:],depth+1)+")"


def module(tables):
    txt="""import Migration.InitialMeanFourier

/-! Integer coefficients reconstructed by factor_replay.py. -/
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer
open ExactInitial.Packed
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
"""
    for name,rows in tables.items():
        txt+=f"\ndef sample{name} : Table :=\n  "+table(rows)+"\n"
    txt+="\nend MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer\n"
    return txt.encode("utf8")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",type=Path)
    p.add_argument("--out",type=Path)
    p.add_argument("--lean",type=Path,default=here.parents[2]/"Migration")
    args=p.parse_args()
    record=json.loads((here/"factor_witness.json").read_bytes())
    if args.archive:
        for layer in record["archives"]:
            check_archive(args.archive,layer)
    for name,tables in zip(("FactorData","FactorTail"),data(record)):
        raw=module(tables)
        path=(args.out or args.lean)/(name+".lean")
        if args.out:
            args.out.mkdir(parents=True,exist_ok=True)
            path.write_bytes(raw)
        assert path.read_bytes()==raw
        print(name,len(raw),sha256(raw).hexdigest())


if __name__=="__main__":
    main()

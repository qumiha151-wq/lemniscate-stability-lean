"""Produce the two cubic witnesses, using only rational arithmetic.
Run alongside scalar_audit.py, with --archive pointing to the Radau archive.
The input scalars suggest control points only. Neither differential
inequality follows from this generation step.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import struct
from zipfile import ZipFile
from scalar_audit import polynomials

D = 10**12
nodes = [Q(j,4) for j in (0,1,3,4)]


def evaluate(pair, t):
    x = 2*t-1
    a, b, *u = pair
    c0 = (a+b)/2 - sum(u[::2])
    c1 = (b-a)/2 - sum(u[1::2])
    out = c0+c1*x
    y, z = Q(1), x
    for c in u:
        y, z = z, 2*x*z-y
        out += c*z
    return out


def exp15(x):
    y = Q(1)
    for j in range(15,0,-1):
        y = 1+x*y/j
    return y


def cubic(values):
    a, u, v, d = values
    r = 64*u-27*a-d
    s = 64*v-a-27*d
    b, c = (3*r-s)/72, (3*s-r)/72
    for x, w in zip(nodes, values):
        assert a*(1-x)**3 + 3*b*x*(1-x)**2 + 3*c*x*x*(1-x) + d*x**3 == w
    return tuple(round(D*y) for y in (a,b,c,d))


def rows(archive):
    out = []
    for i in range(227):
        with ZipFile(archive/"radau_tight_slabs"/("s%03d.npz" % i)) as z:
            for j in range(2):
                raw = polynomials(z,"scalar_",j,12,3)
                coeff = [tuple(map(Q, r)) for buf in raw for r in struct.iter_unpack("<ddd",buf)]
                e, c, _ = zip(*coeff)
                log = [evaluate(e,t) for t in nodes]
                B = [(Q(232,1000)+Q(9,10**6)*(2*i+j+t)-evaluate(c,t))/(8*exp15(u))
                     for t,u in zip(nodes,log)]
                out.append((cubic(log),cubic(B)))
    assert len(out) == 454
    assert out[0][0][0] == 0 and out[0][1][0] == 29*10**9
    for prev, cur in zip(out, out[1:]):
        assert all(p[-1] == c[0] for p,c in zip(prev,cur))
    return out


def render(table):
    fmt = lambda c: "⟨" + ", ".join(map(str,c)) + "⟩"
    return ",\n".join("  ⟨"+fmt(e)+", "+fmt(B)+"⟩" for e,B in reversed(table))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--check",type=Path,help="ScalarTable.lean")
    p.add_argument("--rows",type=Path,help="write the Lean list body alone")
    args = p.parse_args()
    table = rows(args.archive)
    content = render(table)
    if args.check:
        text = args.check.read_text("utf8")
        assert text.split("def rows : List Twin := [\n")[1].split("\n]\n")[0] == content
    if args.rows:
        args.rows.write_bytes(content.encode("utf8"))
    print(len(table), table[0], table[-1])
    print(min(min(e) for e,b in table),max(max(e) for e,b in table))


if __name__ == "__main__":
    main()

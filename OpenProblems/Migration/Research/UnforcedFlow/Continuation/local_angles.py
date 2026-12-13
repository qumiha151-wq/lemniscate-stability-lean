"""Exact two-layer angles in powers of y = 2*u-1, 0 <= u <= 1.

panels(archive, project) yields (forward index, normalized duration, Q).
Q[m][k] = [Re, Im] is the nonnegative complex Fourier coefficient
of y**m, in units of 2**-1074, without the extra constant pi.
compress(Q, d, N, bits) returns rounded coefficients and three error bounds.
Uses only the Python standard library and the adjacent scalar_audit.py.
"""
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from runpy import run_path
import struct
from zipfile import ZipFile


BASE = 1074
# Every nonzero component in these files is exactly representable at this
# working scale. Check this while decoding to keep intermediate integers small.
WORK = 256
UNIT = 1 << 52
MASK = UNIT - 1
WORD = struct.Struct("<Q")
PAIR_HASH = "6c8baf9ae63ad1c3eea4137658f60d1913756cbd89d64e9d6894fe8f68d80649"


def _decode(data):
    out = []
    bias = BASE + 1 - WORK
    for w, in WORD.iter_unpack(data):
        e = (w >> 52) & 2047
        if e < bias or e == 2047:
            if w & ((1 << 63)-1):
                raise ValueError("Component outside the checked binary64 range")
            out.append(0)
        else:
            a = ((w & MASK) + UNIT) << (e-bias)
            out.append(-a if w >> 63 else a)
    return out


def _matrix():
    # T_n(y) minus the affine function with the same endpoint values.
    cheb = [[1]+[0]*16, [0,1]+[0]*15]
    for n in range(2,17):
        prev = [0] + cheb[-1][:-1]
        cheb.append([2*b-a for a,b in zip(cheb[-2],prev)])
    for n in range(2,17):
        cheb[n][n % 2] -= 1
    return [[(n,cheb[n][m]) for n in range(2,17) if cheb[n][m]]
            for m in range(17)]


MATRIX = _matrix()


def _layer(z, side, degree, width, read):
    for key in ("left","right"):
        yield _decode(read(z,key+str(side),"<c16",(width,)))
    tail = memoryview(read(z,"tail"+str(side),"<c16",(degree-1,width)))
    step = width*16
    for j in range(degree-1):
        yield _decode(tail[j*step:(j+1)*step])


def _combined(high, low):
    cols = list(low)
    for n,row in enumerate(high):
        dst = cols[n]
        assert len(row) <= len(dst)
        dst[:len(row)] = [a+b for a,b in zip(row,dst)]
    assert len(cols) == 17 and all(c[1] == 0 for c in cols)
    return cols


def _powers(cols):
    left,right = cols[:2]
    result = []
    for m,weights in enumerate(MATRIX):
        # Use one additional bit for (left+right)/2 and (right-left)/2.
        if m == 0:
            vals = [a+b for a,b in zip(left,right)]
        elif m == 1:
            vals = [b-a for a,b in zip(left,right)]
        else:
            vals = [0]*len(left)
        for n,c in weights:
            if m < 2:
                c *= 2
            vals = [x+c*y for x,y in zip(vals,cols[n])]
        shift = BASE - WORK - (m < 2)
        result.append([[vals[k] << shift, vals[k+1] << shift]
                       for k in range(0,len(vals),2)])
    return result


def panels(archive, project):
    """Stream the 454 half-slabs in forward order. h is an exact Fraction.

    archive contains the two *_slabs directories. project is the Migration
    project containing Research/UnforcedFlow/Elementary/check_tube.py.
    """
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks remain active")
    archive = Path(archive)
    parser = run_path(str(Path(__file__).with_name("scalar_audit.py")))
    check = Path(project)/"Research"/"UnforcedFlow"/"Elementary"/"check_tube.py"
    src, _, _, _, _, mesh, rad = run_path(str(check))["load"]()
    knots = mesh["knots"]
    assert len(src["rows"]) == len(rad["rows"]) == 227
    assert len(knots) == 228 and knots[0] == 0 and mesh["time_scale"] > 0
    assert rad["degree"] == 12
    digest = sha256()
    for j,source in enumerate(src["rows"]):
        hi = rad["rows"][j]
        assert hi["i"] == source["i"] == j and len(source["sub"]) == 2
        h = Fraction(knots[j+1]-knots[j], 2*mesh["time_scale"])
        assert h > 0
        raw = []
        for k,tag in enumerate(("high_sha256","low_sha256")):
            blob = (archive/parser["LAYERS"][k]/f"s{j:03d}.npz").read_bytes()
            code = sha256(blob).digest()
            assert code.hex() == source[tag]
            digest.update(code)
            raw.append(BytesIO(blob))
        with ZipFile(raw[0]) as z, ZipFile(raw[1]) as w:
            for side,sub in enumerate(source["sub"]):
                meta = hi["sub"][side]
                assert Fraction(*meta["begin"]) == Fraction(side,2)
                assert Fraction(*meta["end"]) == Fraction(side+1,2)
                assert sub["p"] == 16 and sub["K"] >= hi["K"]
                high = _layer(z,side,12,hi["K"]+1,parser["read_npy"])
                low = _layer(w,side,16,sub["K"]+1,parser["read_npy"])
                yield 2*j+side, h, _powers(_combined(high,low))
    assert digest.hexdigest() == PAIR_HASH


def compress(Q, d, N, bits):
    """Round to powers 0..d, modes 0..N and units 2^-bits, ties toward +inf.

    The three Fractions are exact weighted l1 discrepancies in the physical
    coefficient units, bounding spatial derivative errors of orders 0,1,2
    for all |y| <= 1. Positive modes count twice, zero counts once for j=0.
    """
    if min(d,N,bits) < 0:
        raise ValueError("Nonnegative degrees and bit count required")
    delta = BASE - bits
    half = (1 << (delta-1)) if delta > 0 else 0
    q = []
    residual = [0]*len(Q[0])
    for m,row in enumerate(Q):
        keep = min(N+1,len(row)) if m <= d else 0
        if m <= d:
            small = []
            for k in range(keep):
                a,b = row[k]
                if delta > 0:
                    x,y = (a+half) >> delta, (b+half) >> delta
                    residual[k] += abs(a-(x << delta)) + abs(b-(y << delta))
                else:
                    x,y = a << -delta, b << -delta
                small.append([x,y])
            small.extend([0,0] for _ in range(N+1-keep))
            q.append(small)
        for k in range(keep,len(row)):
            a,b = row[k]
            residual[k] += abs(a)+abs(b)
    q.extend([[0,0] for _ in range(N+1)] for _ in range(d+1-len(q)))
    e0,e1,e2 = residual[0],0,0
    for k in range(1,len(residual)):
        e = 2*residual[k]
        e0 += e
        e1 += k*e
        e2 += k*k*e
    return q, tuple(Fraction(v,1 << BASE) for v in (e0,e1,e2))

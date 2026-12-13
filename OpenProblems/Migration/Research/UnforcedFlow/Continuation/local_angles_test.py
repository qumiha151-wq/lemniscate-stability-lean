"""Independent round-trip and compression tests for local_angles.py.

Use --archive DIR --project DIR. By default check all frequencies at the
first and last panels and selected frequencies on all others. --full checks
all frequencies of all panels. No files are written.
"""
import argparse
from fractions import Fraction
from itertools import zip_longest
from math import comb
from pathlib import Path
from struct import Struct
from time import perf_counter
from zipfile import ZipFile

from local_angles import panels, compress


S = 257
DOUBLE = Struct("<dd")
LAYER_DIRS = ("radau_tight_slabs","correct_early_slabs")


def _int(x):
    n,d = x.as_integer_ratio()
    assert d <= 1 << S
    return n << (S+1-d.bit_length())


def _buffer(z,name):
    buf = z.read(name+".npy")
    assert buf[:8] == b"\x93NUMPY\x01\x00"
    return memoryview(buf)[10+int.from_bytes(buf[8:10],"little"):]


def _columns(root,j,side,keys):
    """Decode independently as binary64 rationals. Use explicit zero padding."""
    cols = [[0]*(2*len(keys)) for _ in range(17)]
    sizes = []
    for folder,n in zip(LAYER_DIRS,(12,16)):
        with ZipFile(root/folder/f"s{j:03d}.npz") as z:
            l,r,t = [_buffer(z,s+str(side)) for s in ("left","right","tail")]
        width = len(l)
        assert width == len(r) and width % 16 == 0 and len(t) == (n-1)*width
        sizes.append(width//16)
        for idx,data in enumerate([l,r]+[t[a*width:(a+1)*width] for a in range(n-1)]):
            col = cols[idx]
            for i,k in enumerate(keys):
                if 16*k < width:
                    x,y = DOUBLE.unpack_from(data,16*k)
                    col[2*i] += _int(x)
                    col[2*i+1] += _int(y)
    return max(sizes),cols


def _roundtrip(root,i,Q,keys):
    width,cols = _columns(root,i//2,i%2,keys)
    assert len(Q)==17 and all(len(row)==width for row in Q)
    # Independently invert the basis via the two endpoints and the identity
    # 2^m cos(t)^m = sum_r binom(m,r) exp(i*(m-2r)*t).
    rows = []
    for row in Q:
        vals = [v for k in keys for v in row[k]]
        small = [v >> (1074-S) for v in vals]
        assert all(a == b << (1074-S) for a,b in zip(vals,small))
        rows.append(small)
    left,right = cols[:2]
    assert [sum(c) for c in zip(*rows)] == right, (i,"right")
    even = [sum(c) for c in zip(*rows[::2])]
    assert [2*a-b for a,b in zip(even,right)] == left, (i,"left")
    for n in range(2,17):
        total = [0]*len(left)
        for m in range(n,17,2):
            weight = 2*comb(m,(m-n)//2) << (16-m)
            total = [x+weight*y for x,y in zip(total,rows[m])]
        assert total == [x << 16 for x in cols[n]], (i,n)


def _compression(Q,d,N,bits):
    q,err = compress(Q,d,N,bits)
    assert len(q)==d+1 and all(len(r)==N+1 for r in q)
    assert all(isinstance(z,Fraction) for z in err)
    # Verify the defining half-open rounding interval and recompute all
    # discarded and retained masses with a common integer denominator.
    scale = max(bits,1074)
    qa,qb = scale-1074,scale-bits
    zeros = [0,0]
    sums = [0,0,0]
    for m,(big,small) in enumerate(zip_longest(Q,q,fillvalue=[])):
        for k,(a,b) in enumerate(zip_longest(big,small,fillvalue=zeros)):
            er = (a[0] << qa) - (b[0] << qb)
            ei = (a[1] << qa) - (b[1] << qb)
            if k<=N and m<=d:
                assert -(1<<qb) <= 2*er < (1<<qb)
                assert -(1<<qb) <= 2*ei < (1<<qb)
            mass = (1 if k==0 else 2)*(abs(er)+abs(ei))
            for order in range(3):
                sums[order] += mass*k**order
    assert err == tuple(Fraction(z,1<<scale) for z in sums)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive",required=True,type=Path)
    ap.add_argument("--project",required=True,type=Path)
    ap.add_argument("--full",action="store_true")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    for bits in (0,1073,1074,1075):
        _compression([[[1,-1],[-3,5]],[[4,0],[7,3]]],3,2,bits)
    start = perf_counter()
    count = modes = rounded = 0
    for i,h,Q in panels(args.archive,args.project):
        assert i == count and h>0 and isinstance(h,Fraction)
        if i%2:
            assert h == hprev
        hprev = h
        K = len(Q[0])-1
        keys = range(K+1) if args.full or i in (0,453) else sorted(
            set([0,1,2,24,48,64,K//2,K-1,K,i%(K+1)]))
        _roundtrip(args.archive,i,Q,keys)
        if args.full or i in (0,1,44,159,217,268,311,353,354,424,441,453):
            _compression(Q, (i%7)+10, min(K,4096), 76+i%32)
            rounded += 1
        modes += len(keys)
        count += 1
        if count%100==0:
            print(count,"panels checked",flush=True)
    assert count == 454
    print("Verified",count,"panels,",modes,"modes,",rounded,
          "complete compression checks in",round(perf_counter()-start,2),"s")


if __name__ == "__main__":
    main()

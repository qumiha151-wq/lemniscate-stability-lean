"""Exact integer check of all Green columns for the rotating profile.

Run python -B exact_green.py next to front_data.py. The fallback path is
for standalone tests in the work directory of this repository.
"""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions must be enabled")

if not Path(__file__).with_name("front_data.py").is_file():
    sys.path.append(str(Path(__file__).resolve().parents[3] / "outputs/open-problems/LengthGrowth/Research/RotatingFront"))
from front_data import (q, bits, step, length, count, order_y, order_v, eye, poly,
                        norm, mm, sub, mag, mv, terminal, offset)

block = 64


def product(A, B):
    return mm(A, B, 0)


def short(mats):
    """Bounds for all prefix, suffix and subword norms at the full cell scale."""
    n = len(mats)
    if n == 1:
        m = mats[0]
        u = max(q, norm(m))
        return m, u, u, u
    assert n % 2 == 0
    A, f, g, u = short(mats[:n//2])
    B, h, k, v = short(mats[n//2:])
    sh = bits*(n//2)
    return (product(B, A), max(f << sh, h*norm(A)),
            max(k << sh, norm(B)*g), max(u << sh, v << sh, h*g))


def green(mats, B):
    assert len(mats) == 896 and block == 64
    I = eye(5, 1)
    W = [[[row[1], row[4]] for row in I]]
    coarse = []
    sh = bits*block
    for i in range(0, len(mats), block):
        cell = mats[i:i+block]
        A, _, _, c = short(cell)
        assert c <= 8700 << sh
        coarse.append(A)
        W.append(product(A, W[-1]))
        p = s = I
        for j in range(1, block):
            p = product(cell[j-1], p)
            s = product(s, cell[-j])
            assert norm(p) <= 21 << (bits*j)
            assert norm(s) <= 28 << (bits*j)
    Q = [B]
    for A in reversed(coarse):
        Q.append(product(Q[-1], A))
    Q.reverse()
    (a, b), (c, d) = product(Q[0], W[0])
    det = a*d-b*c
    assert det != 0
    adj = [[d, -b], [-c, a]]
    Z = [product(w, adj) for w in W]
    prefix = 0
    for i, (z, qj) in enumerate(zip(Z, Q)):
        assert norm(sub(eye(5, det), product(z, qj))) <= 4*abs(det)
        # prefix = max_{l < i} ||W_l adj|| * q^(64*(i-1-l))
        if i:
            assert (prefix * norm(qj) << sh) <= 2*abs(det)
        prefix = max(prefix << sh, norm(z))
        assert (norm(z) << (bits + (14-i)*sh)) <= abs(det)
        if i < 14:
            A = [[det*x for x in row] for row in coarse[i]]
            residual = norm(sub(A, product(Z[i+1], qj)))
            assert 100*residual <= (141 if i == 0 else 120) * abs(det) << sh
    assert 141*6**13 < 16*100*5**13
    assert max(21*16*28, 21*2*28+8700) <= 10000 and 21 <= 30


def verify():
    assert (bits, step, length, count, order_y, order_v) == (128, 8, 112, 896, 40, 20)
    p = -809035527403023281106366189113116557190
    o = 39144488583636033607224698318675318085
    assert -237754174*q < 10**8*p < -237754172*q
    assert 11503531*q < 10**8*o < 11503532*q
    B = terminal(o)
    y, mats = [0, p, 0, 0, o], []
    for j in range(count):
        assert 2*abs(y[0]) >= q or 5*abs(y[1]) >= 6*q
        y, A = poly(y, verify=True)
        assert norm(A) <= 3*q
        assert (20*y[0] < -q if j < 20 else 20*y[0] > q)
        mats.append(A)
    assert mag(offset(y))*10**13 < q and mag(mv(B, offset(y), bits))*10**22 < q
    print("Local polynomial checks passed", flush=True)
    green(mats, B)
    print("Compact checks passed")


if __name__ == "__main__":
    verify()

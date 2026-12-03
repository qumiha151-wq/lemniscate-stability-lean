"""Continuous height bounds from Arb Fourier samples and a composite Simpson primitive."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from flint import acb, arb, ctx


SCALE = 10**18


def lower(x):
    return int((x.lower() * SCALE).floor().unique_fmpz())


def upper(x):
    return int((x.upper() * SCALE).ceil().unique_fmpz())


def profile(folder, index, component, count):
    coeff = [acb(0) for _ in range(count)]
    hashes = []
    for name in ('radau_tight_slabs', 'correct_early_slabs'):
        path = folder / name / ('s%03d.npz' % index)
        hashes.append(sha256(path.read_bytes()).hexdigest())
        with np.load(path) as z:
            for k, v in enumerate(z[component]):
                if v == 0:
                    continue
                assert 2*k < count and (k or v.imag == 0)
                a = acb(arb(float(v.real)), arb(float(v.imag)))
                coeff[k] += a
                if k:
                    coeff[-k] += a.conjugate()
    modes = [(k, 2*abs(c)) for k,c in enumerate(coeff[:count//2]) if k and c != 0]
    t1,t2,t3,t4 = [sum((k**order*a for k,a in modes), arb(0)) for order in (1,2,3,4)]
    cells = count//2
    h = 2*arb.pi()/cells
    tangent = [(x.real*count).sin() for x in acb.dft(coeff, inverse=True)]
    sums = [arb(0)]
    for j in range(cells):
        sums.append(sums[-1] + h*(tangent[2*j]+4*tangent[2*j+1]+tangent[(2*j+2)%count])/6)
    closed = [accum - j*sums[-1]/cells for j,accum in enumerate(sums[:-1])]
    center = sum(closed, arb(0))/cells
    # The composite Simpson bound applies also to every partial sum.
    # Closing the primitive costs 2E and
    # subtracting its mean costs another 2E plus the quadrature error
    # for the mean of the closed primitive (its |F''| <= t1).
    fourth = t4+4*t1*t3+3*t2*t2+6*t1*t1*t2+t1**4
    E = 2*arb.pi()*fourth*h**4/2880
    cost = 4*E + t1*h*h*(arb(1)/12+arb(1)/8)
    sample_low = min(x.lower() for x in closed) - center
    sample_high = max(x.upper() for x in closed) - center
    return dict(minimum_lower=lower(sample_low-cost), maximum_upper=upper(sample_high+cost),
                discretization_cost_upper=upper(cost), input_sha256=hashes)


def run(folder, count, output):
    assert count >= 2 and count & (count - 1) == 0
    ctx.prec = 128
    result = dict(bits=ctx.prec, grid_size=count, denominator=SCALE,
                  first=profile(folder, 0, 'left0', count),
                  last=profile(folder, 226, 'right1', count))
    output.write_bytes((json.dumps(result, indent=2)+'\n').encode())
    print(json.dumps(result), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('data',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--grid',type=int,default=131072)
    args=parser.parse_args()
    run(args.data, args.grid, args.output)

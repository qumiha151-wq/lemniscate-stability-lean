"""Certify height ranges for the exact input and the frozen numerical terminal profile."""
from fractions import Fraction
from hashlib import sha256
import argparse
import json
from pathlib import Path

from cartesian_replay import replay, np, here
from initial_support_exact import bounds

def freeze_height(heights, modes=160):
    n = len(heights)
    spectrum = np.fft.rfft(heights) / n
    modes = min(modes, (n - 1) // 2)
    denominator = 2**52
    A = np.rint(2 * denominator * spectrum[1:modes+1].real).astype('int64').tolist()
    B = np.rint(-2 * denominator * spectrum[1:modes+1].imag).astype('int64').tolist()
    return dict(denominator=denominator, constant=int(round(denominator * spectrum[0].real)),
                cosine=A, sine=B, interpolant_tail_l1_diagnostic=float(2*np.sum(abs(spectrum[modes+1:]))))

def exact_fraction(row):
    return Fraction(row['num'], row['den'])

def fraction_row(x):
    return dict(num=x.numerator, den=x.denominator, approx=float(x))

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('source')
    parser.add_argument('out')
    parser.add_argument('--n', type=int, default=6144)
    parser.add_argument('--step', type=float, default=.025)
    parser.add_argument('--modes', type=int, default=160)
    parser.add_argument('--nodes', type=int, default=16384)
    args = parser.parse_args()
    source = here / (args.source + '.curve.json')
    geo = json.loads(source.read_bytes())
    target = json.loads((here / (args.source + '.json')).read_bytes())['physical_scaled_target']
    state = [None]
    def capture(tau, physical, z):
        state[0] = z
    checks = replay(geo, target, args.n, args.step, observe=capture)
    terminal = freeze_height(state[0].imag, args.modes)
    A, B, D = terminal['cosine'], terminal['sine'], terminal['denominator']
    m = len(A)
    derived = dict(scale=1, den=D, modes=m, coef=[
        [[0] * m, [0] * m],
        [[k*b for k,b in enumerate(B,1)], [-k*a for k,a in enumerate(A,1)]]])
    initial = bounds(geo, args.nodes)
    later = bounds(derived, args.nodes)
    shift = Fraction(terminal['constant'], D)
    for key in ('minimum', 'maximum'):
        later[key] = [fraction_row(exact_fraction(row) + shift) for row in later[key]]
    later['material_constant'] = 'original frozen dyadic Fourier constant'
    gap = exact_fraction(later['minimum'][0]) - exact_fraction(initial['maximum'][1])
    result = dict(input_sha256=sha256(source.read_bytes()).hexdigest(), numeric_cartesian=checks,
                  exact_input_height=initial, frozen_terminal_profile=terminal, exact_frozen_terminal_height=later,
                  frozen_pair_gap_lower=fraction_row(gap), actual_trajectory_error_verified=False)
    (here / (args.out + '.json')).write_text(json.dumps(result, indent=2))
    print(checks['n'], checks['end_physical'], float(gap), flush=True)


"""Separate the two physical curves using interval Simpson heights and their center and radius bounds."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


def separate(data, profile, output):
    sources = {}
    def read(path):
        b = path.read_bytes()
        sources[path.name] = sha256(b).hexdigest()
        return json.loads(b)

    shape = read(profile)
    geometry = read(data/'correct_early_geometry.json')
    tube = read(data/'correct_early_unforced_tube.json')
    transport = read(data/'transport_complete.json')
    assert tube['all_454_pass'] and len(geometry['rows']) == len(tube['rows']) == 454
    sec = {k: Fraction(*q) for k,q in read(data/'terminal_section.json')['inputs'].items()}
    scale = shape['denominator']
    final = geometry['rows'][-1]
    offset = max(sec['center_diff'], Fraction(transport['ideal_vertical_center_difference_upper']))
    center = sec['old_center_polynomial'] - sec['old_center_error'] - offset - Fraction(final['vertical_center_difference'])
    rho_lo, rho_hi = Fraction(final['rho_low']), Fraction(final['rho_high'])
    initial = 8 * Fraction(shape['first']['maximum_upper'], scale)
    profile_lower = Fraction(shape['last']['minimum_lower'], scale)
    final_ref = center + min(rho_lo*profile_lower, rho_hi*profile_lower)
    terminal_cost = Fraction(tube['rows'][-1]['derivative_path_upper'][0])
    true_final = final_ref - terminal_cost
    gap = true_final - initial
    assert initial < Fraction(9,40) < true_final
    down = lambda x: x.numerator*scale // x.denominator
    up = lambda x: -down(-x)
    record = dict(denominator=scale, first_height_upper=up(initial),
                  terminal_center_lower=down(center),terminal_reference_height_lower=down(final_ref),
                  terminal_comparison_cost_upper=up(terminal_cost),true_terminal_height_lower=down(true_final),
                  true_separation_lower=down(gap), source_sha256=sources)
    output.write_bytes((json.dumps(record, indent=2)+'\n').encode())
    print(json.dumps(record),flush=True)


if __name__ == '__main__':
    p=ArgumentParser()
    p.add_argument('data',type=Path)
    p.add_argument('profile',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    separate(args.data,args.profile,args.output)

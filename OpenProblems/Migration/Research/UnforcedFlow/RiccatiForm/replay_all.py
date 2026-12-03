"""Independently recompute the eighteen registered numbers on every original source interval."""
import argparse
import hashlib
import json
import re
from pathlib import Path

import numpy as np


GRID = 4398046511104
MANIFEST = '1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773'
FIELD_NAMES = ('v', 'w', 'j', 'c', 'b', 'a', 'dc', 'db', 'da')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def coeff_pairs(r, im):
    assert r.shape == im.shape and np.all(im[:, 0] == 0)
    return [(int(j), int(k), int(r[j, k]), int(im[j, k]))
            for j, k in zip(*np.nonzero((r != 0) | (im != 0)))]


def recompute(coeffs, order, root, source_den):
    p, q = root
    d = 2 * source_den * p**order
    center = error = 0
    for j, k, r, im in coeffs:
        if order == 1:
            r, im = -im, r
        elif order == 2:
            r, im = -r, -im
        elif order == 3:
            r, im = im, -r
        factor = (k*q)**order * GRID * (2 if j == 0 else 1)
        multiplicity = (1 if j == 0 else 2) * (1 if k == 0 else 2)
        zr, zi = r * factor, im * factor
        cr, ci = (2*zr+d)//(2*d), (2*zi+d)//(2*d)
        center += multiplicity*(abs(cr) + abs(ci))
        error += multiplicity*(abs(zr-cr*d) + abs(zi-ci*d))
    return center, error, d


def main(inputs, rows, output, check):
    manifest = inputs / 'frozen_manifest.json'
    assert sha(manifest) == MANIFEST
    pinned = {r['path']: r['sha256'] for r in json.loads(manifest.read_bytes())['files']}
    filenames = ['cheb_adapt.npz', 'cheb_adapt.json', 'riccati_path.json']
    assert all(sha(inputs / f) == pinned[f] for f in filenames)
    angular_den = json.loads((inputs / filenames[1]).read_bytes())['spatial_scale']
    schedule = json.loads((inputs / filenames[2]).read_bytes())['rows']
    table = {}
    hashes = {}
    for i in range(10):
        path = rows / f'RiccatiRoundingRows{i:02}.lean'
        hashes[path.name] = sha(path)
        for line in path.read_text('utf8').splitlines():
            if re.match(r'^  ⟨\d+, ', line):
                nums = tuple(map(int, re.findall(r'\d+', line)))
                assert len(nums) == 24 and nums[0] not in table
                table[nums[0]] = nums
    assert sorted(table) == list(range(46, 227))
    out = []
    with np.load(inputs / filenames[0]) as angular:
        for i, row in sorted(table.items()):
            plan = schedule[i]
            assert plan['i'] == i
            root = (plan['root_num'], plan['root_den'])
            wname = f'riccati_path_witnesses/s{i:03}.npz'
            assert sha(inputs / wname) == pinned[wname]
            angle = coeff_pairs(angular[f'r{i}'], angular[f'i{i}'])
            with np.load(inputs / wname) as witness:
                rr, ii = witness['R'], witness['I']
                arrays = [coeff_pairs(rr[:, j], ii[:, j]) for j in range(3)]
            checks = {}
            by_field = zip(FIELD_NAMES, [angle]*3+arrays*2, (1,2,3,0,0,0,1,1,1),
                           [angular_den]*3+[plan['witness_den']]*6)
            for pos, (field, data, order, den) in enumerate(by_field):
                center, error, d = recompute(data, order, root, den)
                cap, radius = row[2+2*pos:4+2*pos]
                assert center*row[1] == cap*GRID, (i, field, 'center')
                assert error*row[1] == radius*d*GRID, (i, field, 'error')
                checks[field] = [center, error, d]
            out.append(dict(source=i, root=root, witness_sha256=pinned[wname], denominator=row[1],
                            nonzero_complex_entries=[len(angle), *map(len, arrays)], sums=checks))
            if (i-45)%20 == 0:
                print('Verified through', i, flush=True)
    content = json.dumps(dict(frozen_manifest_sha256=MANIFEST, registered_row_files=hashes,
        input_sha256={f:pinned[f] for f in filenames}, grid=GRID, intervals=len(out),
        distinct_fields=len(out)*9, integer_identities=len(out)*18, records=out), indent=2)
    receipt = (content.replace('\n', '\r\n')+'\r\n').encode('utf8')
    if check:
        assert output.read_bytes() == receipt, 'The recorded verification result has changed'
    else:
        output.write_bytes(receipt)
    print(len(out), 'intervals;', 18*len(out), 'integer identities', sha(output), flush=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--inputs', type=Path, required=True)
    cli.add_argument('--rows', type=Path, required=True)
    cli.add_argument('--output', type=Path, required=True)
    cli.add_argument('--check', action='store_true', help='compare the existing receipt byte for byte')
    args = cli.parse_args()
    main(args.inputs, args.rows, args.output, args.check)

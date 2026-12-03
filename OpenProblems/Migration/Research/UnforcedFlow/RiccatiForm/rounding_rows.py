"""Regenerate the Lean rounding rows from the published Fourier input archive."""
import argparse
import math
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

from coefficients import field, propagated, read
from combine_coefficients import assemble, read_records


def integer_cap(value, denominator):
    result = value * denominator
    assert result.denominator == 1
    return result.numerator


def render(base, records):
    assemble(base, records)
    angular = np.load(base/'cheb_adapt.npz')
    scale = read(base/'cheb_adapt.json')['spatial_scale']
    plan = read(base/'riccati_path.json')['rows']
    result = []
    for rec in records:
        i = rec['index']
        p,q = rec['root']
        F = 2**rec['bits']
        r,im = angular['r'+str(i)],angular['i'+str(i)]
        pairs = [field(r,im,k,scale,p,q,F)[1:] for k in (1,2,3)]
        with np.load(base/'riccati_path_witnesses'/f's{i:03}.npz') as w:
            wr,wi = w['R'],w['I']
        pairs.extend(field(wr[:,k],wi[:,k],d,plan[i]['witness_den'],p,q,F)[1:]
                     for d in (0,1) for k in range(3))
        assert [z[1] for z in propagated(pairs)] == [Q(*a) for a in rec['rounding_errors']]
        L = math.lcm(*(value.denominator for pair in pairs for value in pair))
        fields = [f'⟨{integer_cap(n,L)}, {integer_cap(e,L)}⟩' for n,e in pairs]
        numbers = [i,L,*fields,*rec['coefficient_sums'],rec['error_upper_trillionths']]
        result.append('  ⟨'+', '.join(map(str,numbers))+'⟩')
    return result


def save(out, rows, check):
    chunks = [rows[i:i+20] for i in range(0,len(rows),20)]
    names = []
    for i, chunk in enumerate(chunks):
        name = f'RiccatiRoundingRows{i:02}'
        names.append(name)
        text = ('import Migration.RiccatiRounding\n\nnamespace MigrationGeometry.NormalJacobi.Rounding\n'
                f'def sourceRows{i:02} : List Row := [\n'+',\n'.join(chunk)+'\n]\n\n'
                'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
                f'theorem passes{i:02} : sourceRows{i:02}.all Row.passes=true := by decide +kernel\n'
                'end MigrationGeometry.NormalJacobi.Rounding\n')
        data = text.encode()
        assert len(data) < 60000
        path = out/(name+'.lean')
        if check:
            assert path.read_bytes() == data
        else:
            path.write_bytes(data)
    text = ['import Migration.RiccatiRoundingTransfer',*(f'import Migration.{n}' for n in names),'','namespace MigrationGeometry.NormalJacobi.Rounding','',
            'def allRows : List Row := '+' ++ '.join(f'sourceRows{i:02}' for i in range(len(chunks))),'',
            'theorem all_pass : allRows.all Row.passes=true := by',
            '  simp only [allRows,List.all_append,'+', '.join(f'passes{i:02}' for i in range(len(chunks)))+', Bool.and_self]','',
            'theorem passes_of_mem {r : Row} (h : r∈allRows) : r.passes=true :=',
            '  List.all_eq_true.mp all_pass r h','',
            '/-- Correspondence to the two physical subintervals of each source slab,',
            'including the six subintervals that use a curvature bound. -/',
            'def matchesPhysicalRows (p : Row × ℕ) := p.1.source==p.2+46 &&',
            '  [2*p.1.source,2*p.1.source+1].all (fun n => match MixedCertificate.rows[n]? with',
            '    | some (some q) => q.ideal==p.1.charge',
            '    | some none => MixedCertificate.universal n',
            '    | none => false)','',
            'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
            'theorem physical_rows : allRows.length=181 ∧ allRows.zipIdx.all matchesPhysicalRows=true := by',
            '  decide +kernel','','end MigrationGeometry.NormalJacobi.Rounding',
            '#print axioms MigrationGeometry.NormalJacobi.Rounding.all_pass',
            '#print axioms MigrationGeometry.NormalJacobi.Rounding.physical_rows','']
    data = '\n'.join(text).encode()
    path = out/'RiccatiRoundingCertificate.lean'
    if check:
        assert path.read_bytes() == data
    else:
        path.write_bytes(data)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',required=True,type=Path)
    parser.add_argument('--records',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    save(args.output,render(args.inputs,read_records(args.records)),args.check)

"""Assemble the coefficient and curvature-only alternatives in physical time order."""
from argparse import ArgumentParser
from base64 import b64decode
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import lzma

S=10**12
FALLBACK=set(range(46))|{219,220,223}
HASH={
    'cheb_adapt.npz':'5214b90ff6d55b3d61fa6b2bbf5598cd3625f5f249a982c58680560b8da0cb62',
    'cheb_adapt.json':'1faeef9783f7c08485c2e8eb2ee37680acde0abf5c4b6bb90dda7af946fe65e6',
    'riccati_path.json':'fcef4f808278fba6a4b80e10707064ccc65fc28c975d9d506937e28c2dabf3dc',
    'transport_complete.json':'9e08072064ad5e1c1d0d4299cbd347d313e4895bf6d5bd0af331ee62c08b3fba',
    'curvature_caps.json':'5a030e22d879465f7bfd4164f3d4f14451923b0dca0197ee829e9ad46fbc90f5',
    'physical_tube.json':'6895eaa17f0f16cf9c0a934ef6a4d55ef07817106fe4fbd6fc1f7d589c044ef3'}


def upper(x):
    return max(Q(x),Q(float(x)))


def ceil(a):
    return -((-a.numerator)//a.denominator)


def read_records(path):
    if path.suffix=='.json':
        return json.loads(path.read_bytes())
    return json.loads(lzma.decompress(b64decode(path.read_bytes(),validate=True)))


def assemble(base,records):
    manifest=(base/'frozen_manifest.json').read_bytes()
    assert sha256(manifest).hexdigest()=='1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773'
    pinned={row['path']:row['sha256'] for row in json.loads(manifest)['files']}
    tables={}
    for name,digest in HASH.items():
        raw=(base/name).read_bytes()
        assert sha256(raw).hexdigest()==digest==pinned[name]
        if name in ('riccati_path.json','transport_complete.json','curvature_caps.json','physical_tube.json'):
            tables[name]=json.loads(raw,parse_float=str)['rows']
    assert [r['index'] for r in records]==list(range(46,227))
    assert len(tables['riccati_path.json'])==227
    assert all(len(tables[n])==454 for n in ('transport_complete.json','curvature_caps.json','physical_tube.json'))
    coeff={}
    for row in records:
        i=row['index']
        spec=tables['riccati_path.json'][i]
        assert row['root']==[spec['root_num'],spec['root_den']]
        name='riccati_path_witnesses/s%03d.npz'%i
        assert sha256((base/name).read_bytes()).hexdigest()==pinned[name]==row['witness_sha256']
        assert row['bits']==42 and row['common_denominator']==40*(2**42)**4
        assert len(row['coefficient_sums'])==len(row['rounding_errors'])==3
        errs=[Q(n,row['common_denominator'])+Q(*radius)
              for n,radius in zip(row['coefficient_sums'],row['rounding_errors'])]
        assert min(errs)>=0
        value=ceil(S*(max(errs[:2])+errs[2]))
        assert value==row['error_upper_trillionths']
        coeff[i]=value
    rows=[]
    for n in range(454):
        i,j=divmod(n,2)
        tr,phys,tube=[tables[name][n] for name in
                      ('transport_complete.json','physical_tube.json','curvature_caps.json')]
        assert all((t['i'],t['j'])==(i,j) for t in (tr,phys,tube))
        if i in FALLBACK:
            rows.append(None)
            continue
        root=Q(*records[i-46]['root'])
        assert root==Q(float(phys['root']))==Q(float(tube['root']))
        V,W,J=[upper(z)/root**order for order,z in enumerate(tr['normal_vw_bounds'],1)]
        a,b,c=map(upper,phys['metric_error_normalized'])
        metric=max(Q(5,2)*(2*V+a)*a,
            3*(2*W+b)*b+Q(7,2)*(V*c+(J+c)*a)+5*(V+a)**3*a)
        V,W=map(upper,tube['reference'][:2])
        a,b=map(upper,tube['curvature_box'])
        perturb=max((2*W+b)*b/2+5*(V+a)**3*a,Q(5,2)*(2*V+a)*a)+Q(7,2)*(V*b+(W+b)*a)
        charges=[coeff[i],ceil(S*upper(tr['loss'])),ceil(S*metric),ceil(S*perturb)]
        assert min(charges)>=0 and sum(charges)<S//40,(n,charges)
        rows.append(charges)
    assert sum(v is None for v in rows)==98
    return rows


def lean(rows):
    start="""import Migration.RiccatiEarlyFallback
import Migration.RiccatiFourierForm
import Migration.RiccatiMetricTransfer

namespace MigrationGeometry.NormalJacobi.MixedCertificate

structure Charges where
  ideal : ℕ
  transport : ℕ
  metric : ℕ
  tube : ℕ
  deriving Repr

def Charges.total (q : Charges) := q.ideal+q.transport+q.metric+q.tube
def scale : ℕ := 10^12

/-- The order is the physical time order. A missing charge uses the universal
curvature estimate on that row. -/
def rows : List (Option Charges) := [
"""
    body=',\n'.join('  none' if q is None else '  some ⟨'+', '.join(map(str,q))+'⟩' for q in rows)
    tail="""
]

def universal (n : ℕ) : Bool := decide (n<92 ∨ (438≤n ∧ n<442) ∨ (446≤n ∧ n<448))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows : rows.length=454 ∧ (rows.filterMap id).length=356 ∧
    (rows.zipIdx.all (fun p=>p.1.isNone==universal p.2))=true ∧
    (rows.filterMap id).all (fun q=>decide (40*(q.total+2704547000)<scale))=true := by
  decide +kernel

/-- A uniform reserve greater than 0.002704547 remains on every
coefficient-certified physical time subdivision. -/
theorem physical_reserve {q : Charges} (h : q ∈ rows.filterMap id) :
    (q.ideal:ℝ)/scale+(q.transport:ℝ)/scale+(q.metric:ℝ)/scale+(q.tube:ℝ)/scale+
      (2704547000:ℝ)/scale < 1/40 := by
  have n:=of_decide_eq_true (List.all_eq_true.mp all_rows.2.2.2 q h)
  have y : (40:ℝ)*((q.ideal:ℝ)+q.transport+q.metric+q.tube+2704547000)<(scale:ℝ) := by
    exact_mod_cast (show 40*(q.ideal+q.transport+q.metric+q.tube+2704547000)<scale from n)
  norm_num [scale] at y ⊢
  linarith

end MigrationGeometry.NormalJacobi.MixedCertificate
#print axioms MigrationGeometry.NormalJacobi.MixedCertificate.physical_reserve
"""
    return (start+body+tail).encode()


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--inputs',type=Path,required=True)
    parser.add_argument('--records',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    rows=assemble(args.inputs,read_records(args.records))
    tight=max((sum(z),n) for n,z in enumerate(rows) if z is not None)
    print('356 coefficient rows, 98 curvature rows, minimum reserve in trillionths',S//40-tight[0],'on row',tight[1])
    result=lean(rows)
    if args.check:
        assert args.output.read_bytes()==result
    else:
        args.output.write_bytes(result)

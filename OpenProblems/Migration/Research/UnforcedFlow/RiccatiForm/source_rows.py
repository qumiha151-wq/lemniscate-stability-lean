"""Convert frozen Fourier arrays to exact Lean integer data for any single source slab."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

def digest(path):return sha256(path.read_bytes()).hexdigest()
def write(path,content,check):
    data=content.encode('utf8')
    if check: assert path.read_bytes()==data,path
    else:path.write_bytes(data)

def sparse(real,imag):
    result=[(int(j),int(k),int(real[j,k]),int(imag[j,k])) for j,k in zip(*np.nonzero((real!=0)|(imag!=0)))]
    # Restore both arrays from the sparse representation before emitting it.
    rr=np.zeros_like(real);ii=np.zeros_like(imag)
    for j,k,r,z in result: rr[j,k]=r;ii[j,k]=z
    assert np.array_equal(rr,real) and np.array_equal(ii,imag)
    assert np.all(imag[:,0]==0)
    return result

def generate(i,inputs,out,check=False,report_directory=None):
    assert 46<=i<=226
    man=inputs/'frozen_manifest.json'
    assert digest(man)=='1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773'
    pinned={r['path']:r['sha256'] for r in json.loads(man.read_bytes())['files']}
    filenames=['cheb_adapt.npz','cheb_adapt.json','riccati_path.json',f'riccati_path_witnesses/s{i:03}.npz']
    hashes={f:digest(inputs/f) for f in filenames}
    assert all(hashes[f]==pinned[f] for f in filenames)
    plan=json.loads((inputs/filenames[2]).read_bytes())['rows'][i]
    thetaDen=json.loads((inputs/filenames[1]).read_bytes())['spatial_scale']
    assert plan['i']==i
    p=plan['root_num'];q=plan['root_den'];wd=plan['witness_den']
    tags=['angle','witnessC','witnessB','witnessA']
    with np.load(inputs/filenames[0]) as a:
        rr,ii=a[f'r{i}'],a[f'i{i}']
        data=[sparse(rr,ii)];shapes=[rr.shape]
    with np.load(inputs/filenames[3]) as a:
        rr,ii=a['R'],a['I']
        data.extend(sparse(rr[:,k],ii[:,k]) for k in range(3))
        shapes.extend([rr[:,0].shape]*3)
    ns=f'MigrationGeometry.NormalJacobi.Rounding.Input.Source{i:03}'
    sourcePrefix=f'FourierSource{i:03}'
    names=[]
    for tag,rows in zip(tags,data):
        mod=sourcePrefix+tag[0].upper()+tag[1:];names.append(mod)
        text=['import Migration.FourierRawData','',f'namespace {ns}','']
        chunks=[]
        for j in range(0,len(rows),100):
            chunk=f'{tag}Block{j//100:03}';chunks.append(chunk)
            text.extend([f'def {chunk} : List Raw := [',',\n'.join('  ⟨%d, %d, %d, %d⟩'%r for r in rows[j:j+100]),']',''])
        text.extend([f'def {tag} : List Raw := '+' ++ '.join(chunks),'',f'end {ns}',''])
        write(out/(mod+'.lean'),'\n'.join(text),check)
    group,offset=divmod(i-46,20)
    text=['import Migration.FourierRawFields',f'import Migration.RiccatiRoundingRows{group:02}',
          *(f'import Migration.{m}' for m in names),'',f'namespace {ns}','',
          f'def certifiedRow : Row := sourceRows{group:02}[{offset}]\'(by decide)','',
          'set_option maxHeartbeats 0 in','theorem row_passes : certifiedRow.passes=true := by',
          f'  apply List.all_eq_true.mp passes{group:02}',
          '  exact List.getElem_mem _','']
    fields=['v','w','j','c','b','a','dc','db','da']
    for f,tag,order,den in zip(fields,[tags[0]]*3+tags[1:]+tags[1:],[1,2,3,0,0,0,1,1,1],[thetaDen]*3+[wd]*6):
        text.extend([f'def {f}Spec : Spec := ⟨{order},{p},{q},{den},4398046511104⟩',
              f'noncomputable def {f}Field := rawField {f}Spec {tag}','',
              'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
              f'theorem {f}_fits : fits {f}Spec {tag} certifiedRow.denominator certifiedRow.{f}=true := by',
              '  decide +kernel','',
              f'theorem {f}_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.{f} ({f}Field t x) :=',
              f'  agrees_of_fits _ _ _ _ {f}_fits t x',''])
    center=lambda z:' '.join(f'({f}Field t x).center' for f in z.split())
    actual=lambda z:' '.join(f'({f}Field t x).actual' for f in z.split())
    names0='v w j dc b';names1='v da b a';namesX='db c b a'
    text.extend(['theorem raw_matrix_margin (t x : ℝ)',
      f'    (h₀ : |riccati00 {center(names0)}-1/40| ≤ (certifiedRow.norm0:ℝ)/(40*(F:ℝ)^4))',
      f'    (h₁ : |riccati11 {center(names1)}-1/40| ≤ (certifiedRow.norm1:ℝ)/(40*(F:ℝ)^4))',
      f'    (hX : |riccati01 {center(namesX)}| ≤ (certifiedRow.normX:ℝ)/(40*(F:ℝ)^4)) :',
      f'    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale+|riccati01 {actual(namesX)}| ≤ riccati00 {actual(names0)} ∧',
      f'    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale+|riccati01 {actual(namesX)}| ≤ riccati11 {actual(names1)} :=',
      '  matrix_margin certifiedRow row_passes _ _ _ _ _ _ _ _ _',
      '    '+' '.join(f'({f}_agrees t x)' for f in fields)+' h₀ h₁ hX','',
      f'end {ns}',f'#print axioms {ns}.raw_matrix_margin',''])
    write(out/(sourcePrefix+'Bounds.lean'),'\n'.join(text),check)
    rec=dict(source_interval=i,root=[p,q],files=hashes,restored_array_shapes=shapes,
        nonzero_complex_entries=dict(zip(tags,map(len,data))),lean_modules=[*names,sourcePrefix+'Bounds'])
    write((report_directory or out)/(sourcePrefix+'Inputs.json'),json.dumps(rec,indent=2)+'\n',check)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=int,required=True)
    parser.add_argument('--inputs',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--report-directory',type=Path)
    a=parser.parse_args()
    generate(a.source,a.inputs,a.output,a.check,a.report_directory)

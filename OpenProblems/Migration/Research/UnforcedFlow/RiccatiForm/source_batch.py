"""Combine already checked source modules and identify the exact registered interval."""
import argparse
from pathlib import Path

def render(first,last,previous=()):
    assert 46<=first<=last<=226
    new_last=previous[0][0]-1 if previous else last
    cursor=new_last+1
    for a,b in previous:
        assert a==cursor and a<=b<=last
        cursor=b+1
    assert cursor==last+1 and first<=new_last
    ns='MigrationGeometry.NormalJacobi.Rounding.Input'
    batch=f'SourceBatch{first:03}to{last:03}'
    text=['import Migration.FourierCertifiedSource','import Migration.RiccatiRoundingCertificate',
          *(f'import Migration.FourierSource{i:03}Bounds' for i in range(first,new_last+1)),
          *(f'import Migration.FourierBatch{a:03}to{b:03}' for a,b in previous),'',
          f'namespace {ns}.{batch}','']
    for i in range(first,new_last+1):
        name=f'Source{i:03}'
        text.extend([f'open {name} in',f'def source{i:03} : CertifiedSource where',
           '  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩',
           '  row := certifiedRow','  row_passes := row_passes','  valid := by','    intro k','    cases k with'])
        text.extend('    | '+f+' => exact '+f+'_fits' for f in ['v','w','j','c','b','a','dc','db','da'])
        text.append('')
    items=', '.join(f'source{i:03}' for i in range(first,new_last+1))
    groups=[f'[{items}]',*(f'SourceBatch{a:03}to{b:03}.sources' for a,b in previous)]
    text.extend(['def sources : List CertifiedSource := '+' ++ '.join(groups),'',
        'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
        f'theorem table_segment : sources.map CertifiedSource.row = (allRows.drop {first-46}).take {last-first+1} := by',
        '  rfl','',
        'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
        f'theorem indices : sources.map (·.row.source)=List.range\' {first} {last-first+1} := by',
        '  decide +kernel',''])
    if first==46 and last==226:
        text.extend([
            'theorem all_registered : sources.map CertifiedSource.row=allRows := by',
            '  rw [table_segment,List.drop_zero,←physical_rows.1,List.take_length]','',
            'theorem physical_registration : (sources.map CertifiedSource.row).zipIdx.all matchesPhysicalRows=true := by',
            '  rw [all_registered]','  exact physical_rows.2','',
            'theorem every_row (r : Row) (h : r∈allRows) : ∃ s∈sources, s.row=r := by',
            '  rw [←all_registered] at h','  exact List.mem_map.mp h',''])
    text.extend([f'end {ns}.{batch}',f'#print axioms {ns}.{batch}.table_segment',''])
    return '\n'.join(text).encode()

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--first',type=int,required=True);p.add_argument('--last',type=int,required=True)
    p.add_argument('--output',type=Path,required=True);p.add_argument('--check',action='store_true')
    p.add_argument('--previous-groups',nargs='*',default=[],help='consecutive existing groups such as 176-199 200-226')
    a=p.parse_args();path=a.output/f'FourierBatch{a.first:03}to{a.last:03}.lean'
    data=render(a.first,a.last,[tuple(map(int,s.split('-'))) for s in a.previous_groups])
    if a.check:assert path.read_bytes()==data
    else:path.write_bytes(data)

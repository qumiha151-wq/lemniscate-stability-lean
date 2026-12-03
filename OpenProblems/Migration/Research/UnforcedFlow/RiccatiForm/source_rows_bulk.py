"""Generate the same raw fields with integer-only kernel certificates for larger runs."""
import argparse
import json
from pathlib import Path
import re
from source_rows import generate,write

def packed_array(original,i,tag,partitioned):
    ns=f'MigrationGeometry.NormalJacobi.Rounding.Input.Source{i:03}'
    raw=[tuple(map(int,r)) for r in re.findall(r'⟨(\d+), (\d+), (-?\d+), (-?\d+)⟩',original)]
    assert raw
    signed=lambda x:2*x if x>=0 else -2*x-1
    unsigned=lambda x:x//2 if x%2==0 else -1-x//2
    encoded=[(t,k,signed(r),signed(im)) for t,k,r,im in raw]
    widths=tuple(max(1,max(v).bit_length()) for v in zip(*encoded))
    masks=[(1<<n)-1 for n in widths]
    lines=['import Migration.FourierPackedData','',f'namespace {ns}','']
    word='⟨'+','.join(map(str,widths))+'⟩'
    chunks=[]
    decoded=[]
    for j in range(0,len(raw),80):
        chunk=encoded[j:j+80];bits=0
        for row in reversed(chunk):
            for v,w in reversed(list(zip(row,widths))):
                bits=(bits<<w)|v
        chunks.append(f'  ({len(chunk)}, 0x{bits:x})')
        for _ in chunk:
            values=[]
            for w,m in zip(widths,masks):
                values.append(bits&m);bits>>=w
            t,k,r,im=values
            decoded.append((t,k,unsigned(r),unsigned(im)))
        assert bits==0
    assert decoded==raw
    if partitioned:
        lines += [f'def {tag}Widths : WordWidths := {word}','']
        names=[]
        for j in range(0,len(chunks),8):
            name=f'{tag}Part{j//8:03}';names.append(name)
            lines.extend([f'def {name} : List (Nat × Nat) := [',',\n'.join(chunks[j:j+8]),']',''])
        lines.extend([f'def {tag}Parts := '+' ++ '.join(names),'',
                      f'def {tag} : List Raw := unpackBlocks {tag}Widths {tag}Parts',''])
    else:
        lines += [f'def {tag} : List Raw := unpackBlocks {word} [',',\n'.join(chunks),']','']
    lines+= [f'end {ns}','']
    return '\n'.join(lines),raw

def convert(i,inputs,registered,out,check=False,partitioned=False,sharded=False,report_directory=None):
    import tempfile
    prefix=f'FourierSource{i:03}'
    group,offset=divmod(i-46,20)
    registered_rows=(registered/f'RiccatiRoundingRows{group:02}.lean').read_text('utf8')
    line=next(line for line in registered_rows.splitlines() if line.startswith(f'  ⟨{i}, '))
    nums=[int(n) for n in re.findall(r'\d+',line)]
    assert len(nums)==24 and nums[0]==i
    L=nums[1]; C=nums[2:20:2]; E=nums[3:20:2]
    source_data={}
    with tempfile.TemporaryDirectory() as scratch:
        temp=Path(scratch)
        generate(i,inputs,temp)
        for name in ['Angle','WitnessC','WitnessB','WitnessA']:
            file=prefix+name+'.lean';tag=name[:1].lower()+name[1:]
            packed,source_data[tag]=packed_array((temp/file).read_text('utf8'),i,tag,partitioned)
            write(out/file,packed,check)
        report=prefix+'Inputs.json';meta=json.loads((temp/report).read_bytes())
        meta['lean_modules'].insert(-1,prefix+'Arithmetic')
        meta['coefficient_encoding']='Least-significant-first bit-packed quadruples with zigzag signed coordinates'
        if partitioned:meta['kernel_group_capacity']=640
        body=(temp/(prefix+'Bounds.lean')).read_text('utf8')
    specs=re.findall(r'^def (\w+)Spec : Spec := (.+)$',body,re.M)
    groups=['angle']*3+['witnessC','witnessB','witnessA']*2
    assert len(specs)==len(groups)==9
    names=['Angle','WitnessC','WitnessB','WitnessA']
    ns=f'MigrationGeometry.NormalJacobi.Rounding.Input.Source{i:03}'
    arithmetic='FourierPackedCounts' if partitioned else 'FourierRawArithmetic'
    lines=['import Migration.'+arithmetic,*(f'import Migration.{prefix}{tag}' for tag in names),
           '',f'namespace {ns}','']
    for (field,spec),data,cap,radius in zip(specs,groups,C,E):
        lines += [f'def {field}Spec : Spec := {spec}','']
        parts=[]
        if partitioned:
            from replay_all import recompute
            order,p,q,den,_=map(int,re.findall(r'\d+',spec))
            raw=source_data[data]
            for j in range(0,len(raw),640):
                a,b,_=recompute(raw[j:j+640],order,(p,q),den)
                group=f'{data}Part{j//640:03}'
                name=f'{field}_{group}'
                lines.extend(['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
                    f'private theorem {name} : packedCounts {field}Spec {data}Widths {group}=({a},{b}) := by',
                    '  decide +kernel',''])
                parts.append((name,a,b))
        lines += [
              'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
              f'theorem {field}_integer_certificate : pureFits {field}Spec {data} {L} {cap} {radius}=true := by']
        if partitioned:
            sa=sum(a for _,a,_ in parts);sb=sum(b for _,_,b in parts)
            by_parts=('exact '+parts[0][0] if len(parts)==1 else
                      'simp only ['+', '.join([data+'Parts','packedCounts_append',*(n for n,_,_ in parts),'addCounts'])+']')
            lines.extend([f'  apply pureFits_of_packedCounts _ _ _ _ _ _ {sa} {sb}',
                          '  · '+by_parts,
                          '  · decide +kernel',''])
        else:lines.extend(['  decide +kernel',''])
        body=body.replace(f'def {field}Spec : Spec := {spec}\n','')
        old=f'theorem {field}_fits : fits {field}Spec {data} certifiedRow.denominator certifiedRow.{field}=true := by\n  decide +kernel'
        assert body.count(old)==1
        body=body.replace(old,old.split('\n')[0]+'\n  rw [←pureFits_eq]\n  exact '+field+'_integer_certificate')
    lines.extend([f'end {ns}',''])
    arithmetic_body='\n'.join(lines)
    if sharded:
        assert partitioned
        spec_name=prefix+'Specs'
        spec_lines=[f'def {field}Spec : Spec := {value}' for field,value in specs]
        spec_body=['import Migration.FourierRawData','',f'namespace {ns}','',*spec_lines,'',f'end {ns}','']
        write(out/(spec_name+'.lean'),'\n'.join(spec_body),check)
        for definition in spec_lines:
            arithmetic_body=arithmetic_body.replace(definition+'\n','')
        pattern=r'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem ([^ ]+) : packedCounts [^\n]+\n  decide \+kernel\n'
        partials=list(re.finditer(pattern,arithmetic_body))
        assert partials
        new_imports=[spec_name]
        for start in range(0,len(partials),8):
            part=prefix+f'ArithmeticPart{start//8:03}';new_imports.append(part)
            declarations=[m[0].replace('private theorem','theorem') for m in partials[start:start+8]]
            imports=[f'import Migration.{n}' for n in [spec_name,*(prefix+x for x in names)]]
            fragment=['import Migration.FourierPackedCounts',*imports,'',f'namespace {ns}','',*declarations,f'end {ns}','']
            write(out/(part+'.lean'),'\n'.join(fragment),check)
        arithmetic_body=re.sub(pattern,'',arithmetic_body)
        arithmetic_body=arithmetic_body.replace(f'namespace {ns}',
            '\n'.join('import Migration.'+m for m in new_imports)+'\n\n'+f'namespace {ns}')
        meta['lean_modules'][-2:-2]=new_imports
        meta['kernel_groups_per_module']=8
    write(out/(prefix+'Arithmetic.lean'),arithmetic_body,check)
    write((report_directory or out)/report,json.dumps(meta,indent=2)+'\n',check)
    body=body.replace('import Migration.FourierRawFields',
         'import Migration.FourierArithmeticTransfer\nimport Migration.'+prefix+'Arithmetic')
    write(out/(prefix+'Bounds.lean'),body,check)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=int,required=True)
    parser.add_argument('--inputs',type=Path,required=True)
    parser.add_argument('--rows',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--report-directory',type=Path)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--partitioned',action='store_true')
    parser.add_argument('--sharded',action='store_true')
    a=parser.parse_args();a.output.mkdir(exist_ok=True)
    convert(a.source,a.inputs,a.rows,a.output,a.check,a.partitioned,a.sharded,a.report_directory)

"""Type-check the physical root assembly independently from the individual arithmetic fragments."""
import json,re
from fractions import Fraction as Q
from mesh_blocks import here,shape_rows
from layout import profiles

for i,e in shape_rows:
    mesh=here/'four_mesh'
    groups=json.loads((mesh/'groups.json').read_bytes())
    src=f'AxisRootBlocks{i}'
    ns='ClosedSimilarity.AxisReturn.'+src
    root=f'AxisRootProfile{i}'
    asm=f'AxisRootAssembly{i}'
    origin=json.loads((profiles/f'profile{i}.json').read_bytes())
    lines=[f'import SolitonClassification.{asm}','noncomputable section','namespace '+ns,
        'open SolitonClassification.Reflected Sixfold.Tape',f'open {root} {asm}',
        'set_option maxRecDepth 2000000','set_option maxHeartbeats 4000000']
    hyps=[];exprs=[];modules=[]
    for wide in (False,True):
        names=groups[f'{i}_{wide}'];pack='w' if wide else 'c'
        tick='bt' if wide else 'ct'
        expr=None
        for count,name in enumerate(names):
            source=(mesh/(name+'.lean')).read_text('utf8')
            statement=re.search(r'^theorem block : (.+?) := by$',source,re.M)[1]
            ids=re.findall(r'\b[bvw]\d+\b',statement)
            for short in ids:
                local=pack+short
                if count==0 or short not in prev:
                    defn=re.search(r'^def '+short+r' : Box := (.+)$',source,re.M)[1]
                    lines.append('def '+local+' : Box := '+defn)
            prev=set(ids)
            statement=re.sub(r'\b([bvw]\d+)\b',lambda m:pack+m[1],statement).replace('tick',tick)
            var=f'h{pack}{count}'
            hyps.append(f'    ({var} : {statement})')
            expr=var if expr is None else f'({expr}).join {var}'
            modules.append(name)
        exprs.append(expr)
    lines+=['theorem root_of_blocks',*hyps,'    : conclusion := by','  apply of_two_tracks',
        '  · convert! '+exprs[0]+' using 1',
        '    rw [show center 2='+origin['parameters'][2]+' by rfl]',
        '    norm_num [ct]',
        '  · convert! '+exprs[1]+' using 1','    norm_num [bt,fixedDuration]',
        '#print axioms root_of_blocks','end '+ns]
    (here/(src+'.lean')).write_bytes(('\n'.join(lines)+'\n').encode())
    top=f'AxisClosedExpander{i}';ns='ClosedSimilarity.AxisReturn.'+top
    lines=['import SolitonClassification.'+m for m in [src,*modules]]
    lines+=['namespace '+ns,'open Sixfold.Tape',f'theorem actual_closed_expander : {root}.conclusion :=',
        f'  {src}.root_of_blocks',*['    '+m+'.block' for m in modules],
        '#print axioms actual_closed_expander','end '+ns]
    (mesh/(top+'.lean')).write_bytes(('\n'.join(lines)+'\n').encode())

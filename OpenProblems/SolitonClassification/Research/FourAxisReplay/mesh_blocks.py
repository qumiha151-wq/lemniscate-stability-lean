"""Generate independent kernel-checkable fragments for all four returning arcs."""
from pathlib import Path
from fractions import Fraction as Q
import json
from layout import here,profiles
shape_rows=[(0,30),(1,32),(2,35),(3,36)]
out=here/'four_mesh'
out.mkdir(exist_ok=True)
def vec(z):return '⟨#['+','.join('⟨%d,%d⟩'%tuple(x) for x in z)+'],rfl⟩'
def rational(q):return f'({q.numerator}/{q.denominator}:ℚ)'
def gen(i,e,wide):
    data=json.loads((here/f'profile{i}_{e}_{int(wide)}.json').read_bytes())
    origin=json.loads((profiles/f'profile{i}.json').read_bytes())
    T=Q(origin['parameters'][2])
    r=Q(1,2**e)
    N=len(data['steps']);h=(T+(r if wide else 0))/N
    stop=N-1 if wide else N
    states=data['steps']+[data['last']]
    width=28 if wide else 60
    starts=list(dict.fromkeys([0,*range(4,stop,width)]))
    mods=[]
    for begin in starts:
        end=min(stop,begin+(4 if begin==0 else width))
        tag='Wide' if wide else 'Center'
        name=f'AxisMesh{i}{tag}{begin:04}'
        mods.append(name)
        lines=['import SolitonClassification.AxisJointSteps','open Set SolitonClassification.Reflected SolitonClassification.Rotating.UniversalMajorant',
            'namespace ClosedSimilarity.AxisReturn.Sixfold.Tape.'+name,'set_option maxHeartbeats 0','set_option maxRecDepth 2000000','set_option Elab.async false',
            f'def tick : ℚ := {rational(h)}','theorem tick_ok : tick∈Icc 0 universalStepCap := by norm_num [tick,universalStepCap]']
        for j in range(begin,end+1):
            lines.append(f'def b{j} : Box := '+vec(states[j]))
            if wide:
                for col,symbol in [(0,'v'),(1,'w')]:
                    lines.append(f'def {symbol}{j} : Box := '+vec(data['columns'][j][col]))
        for j in range(begin,end):
            if wide:
                lines+= [f'theorem cell{j} : Joint tick b{j} b{j+1} v{j} v{j+1} w{j} w{j+1} (tick:ℝ) :=',
                    '  Joint.single tick_ok '+' '.join(['(by decide +kernel)']*6)]
            else:
                lines+=[f'theorem cell{j} : Chain tick b{j} b{j+1} (tick:ℝ) :=',
                    '  Chain.precise_center tick_ok (by decide +kernel) (by decide +kernel)']
        result=f'Joint tick b{begin} b{end} v{begin} v{end} w{begin} w{end}' if wide else f'Chain tick b{begin} b{end}'
        expr=f'cell{begin}'
        for j in range(begin+1,end):expr=f'({expr}).join cell{j}'
        lines += [f'theorem block : {result} ({end-begin}*(tick:ℝ)) := by',f'  convert! {expr} using 1','  ring',
            'end ClosedSimilarity.AxisReturn.Sixfold.Tape.'+name,'#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.'+name+'.block']
        (out/(name+'.lean')).write_text('\n'.join(lines)+'\n',encoding='utf8')
    return mods
if __name__=='__main__':
    groups={f'{i}_{wide}':gen(i,e,wide) for i,e in shape_rows for wide in [False,True]}
    (out/'groups.json').write_text(json.dumps(groups,indent=2))
    print({k:len(v) for k,v in groups.items()})


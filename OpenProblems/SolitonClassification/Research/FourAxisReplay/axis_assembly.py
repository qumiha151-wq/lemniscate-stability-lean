"""Assemble the concrete initial, final and moving-time boxes into each physical root."""
import json,math
from fractions import Fraction as Q
from layout import here,profiles,m
from mesh_blocks import vec,rational,shape_rows
for i,exp in shape_rows:
    origin=json.loads((profiles/f'profile{i}.json').read_bytes())
    T=Q(origin['parameters'][2]);rad=Q(1,2**exp)
    c=json.loads((here/f'profile{i}_{exp}_0.json').read_bytes())
    b=json.loads((here/f'profile{i}_{exp}_1.json').read_bytes());N=len(c['steps'])
    H=(T+rad)/N;start=(N-1)*H;time=list(m.ofq(H-rad));time[1]+=math.ceil(rad*m.M)
    name=f'AxisRootAssembly{i}';root=f'AxisRootProfile{i}';ns='ClosedSimilarity.AxisReturn.'+name
    lines=['import SolitonClassification.'+root,'noncomputable section','namespace '+ns,
           'open Set (Icc)','open Metric SolitonClassification.Rotating SolitonClassification.Reflected',
           'open SolitonClassification.Rotating.UniversalMajorant','open Sixfold (basis)','open Sixfold.Tape',
           'open '+root,'set_option backward.isDefEq.respectTransparency false','set_option maxHeartbeats 2000000','set_option maxRecDepth 2000000',
           'def ct : ℚ := '+rational(T/N),'def bt : ℚ := '+rational(H),f'def prefix : ℝ := {N-1}*(bt:ℝ)',
           'def timeBall : FixedBall := ⟨%d,%d⟩'%tuple(time),
           'def fixed0 : Box := '+vec(c['steps'][0]),'def wide0 : Box := '+vec(b['steps'][0]),
           'def wideLast : Box := '+vec(b['steps'][-1]),
           'def d0 : Box := '+vec(b['columns'][0][0]),'def k0 : Box := '+vec(b['columns'][0][1]),
           'def dLast : Box := '+vec(b['columns'][-1][0]),'def kLast : Box := '+vec(b['columns'][-1][1]),
           'theorem bt_ok : bt∈Icc 0 universalStepCap := by norm_num [bt,universalStepCap]',
           'theorem last_state_small : boxSmall wideLast := by decide +kernel',
           'theorem last_d_small : columnSmall dLast := by decide +kernel',
           'theorem last_k_small : columnSmall kLast := by decide +kernel',
           'theorem last_state : stateStepOn 20 (10^9) timeBall wideLast=stateEnd := by decide +kernel',
           'theorem last_d : advanceColumnOn timeBall wideLast dLast=dEnd := by decide +kernel',
           'theorem last_k : advanceColumnOn timeBall wideLast kLast=kEnd := by decide +kernel',
           'theorem initial_center : BoxContains fixed0 (seed center) := by',
           '  intro j;fin_cases j <;> norm_num [fixed0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seed,start,center]',
           'theorem initial_wide {u : Triple} (hu : u∈closedBall center radius) : BoxContains wide0 (seed u) := by',
           '  have h : ‖u-center‖≤radius := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu',
           '  have v (i : Fin 3) : |u i-center i|≤radius := (norm_le_pi_norm (u-center) i).trans h',
           '  have d := abs_le.mp (v 0);have k := abs_le.mp (v 1)',
           '  rw [show center 0='+origin['parameters'][0]+' by rfl] at d',
           '  rw [show center 1='+origin['parameters'][1]+' by rfl] at k',
           '  norm_num [radius] at d k',
           '  intro i;fin_cases i <;> norm_num [boxFn,wide0,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seed,start,abs_le] <;> constructor <;> linarith',
           'theorem initial_d : BoxContains d0 (seedMap (basis 0)) := by',
           '  intro i;fin_cases i <;> norm_num [d0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seedMap,basis,Pi.single_apply]',
           'theorem initial_k : BoxContains k0 (seedMap (basis 1)) := by',
           '  intro i;fin_cases i <;> norm_num [k0,boxFn,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,seedMap,basis,Pi.single_apply]',
           'theorem residual_time {u : Triple} (hu : u∈closedBall center radius) :',
           '    u 2-prefix∈Icc 0 (universalStepCap:ℝ) ∧ timeBall.Contains mesh (u 2-prefix) ∧ u 2≤prefix+(bt:ℝ) := by',
           '  have h : ‖u-center‖≤radius := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu',
           '  have v := (norm_le_pi_norm (u-center) 2).trans h',
           '  change |u 2-center 2|≤radius at v',
           '  rw [show center 2='+origin['parameters'][2]+' by rfl] at v',
           '  have b := abs_le.mp v',
           '  norm_num [radius,prefix,bt,timeBall,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,universalStepCap,abs_le] at b ⊢',
           '  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩',
           'theorem of_two_tracks (C : Chain ct fixed0 centerEnd (center 2))',
           '    (J : Joint bt wide0 wideLast d0 dLast k0 kLast prefix) : conclusion := by',
           '  have edge := Chain.single (b:=wideLast) bt_ok last_state_small rfl',
           '  have full := J.state.join edge',
           '  apply root_from_terminal_boxes',
           '  · intro u hu t ht',
           '    exact full.margin _ (initial_wide hu) t ⟨ht.1,ht.2.trans (residual_time hu).2.2⟩',
           '  · exact C.endpoint _ initial_center',
           '  · intro u hu',
           '    obtain ⟨ht,hb,_⟩ := residual_time hu',
           '    have z := state_variable_last J.state last_state_small ht hb (initial_wide hu)',
           '    rw [last_state,show prefix+(u 2-prefix)=u 2 by ring] at z;exact z',
           '  · intro u hu',
           '    obtain ⟨ht,hb,_⟩ := residual_time hu',
           '    have z := J.first.variable_last last_state_small last_d_small ht hb (initial_wide hu) initial_d',
           '    rw [last_d,show prefix+(u 2-prefix)=u 2 by ring] at z;exact z',
           '  · intro u hu',
           '    obtain ⟨ht,hb,_⟩ := residual_time hu',
           '    have z := J.second.variable_last last_state_small last_k_small ht hb (initial_wide hu) initial_k',
           '    rw [last_k,show prefix+(u 2-prefix)=u 2 by ring] at z;exact z',
           '#print axioms of_two_tracks','end '+ns]
    (here/(name+'.lean')).write_bytes(('\n'.join(lines).replace('prefix','fixedDuration')+'\n').encode())
    g=json.loads((here/'four_mesh/groups.json').read_bytes())
    groups=[g[f'{i}_{s}'] for s in [False,True]]
    name=f'AxisClosedExpander{i}'
    ns='ClosedSimilarity.AxisReturn.'+name
    lines=['import SolitonClassification.'+s for s in [f'AxisRootAssembly{i}',*groups[0],*groups[1]]]
    lines+=['namespace '+ns,'open Sixfold.Tape','open AxisRootProfile'+str(i)+' AxisRootAssembly'+str(i),
            'noncomputable section','set_option maxRecDepth 2000000','set_option maxHeartbeats 2000000',
            'theorem actual_closed_expander : conclusion := by','  apply of_two_tracks']
    for group in groups:
        expr=group[0]+'.block'
        for z in group[1:]:expr=f'({expr}).join {z}.block'
        # All tick constants in a group have the exact same rational definition.
        steps=','.join(x+'.tick' for x in group)
        lines+=['  · convert! '+expr+' using 1','    norm_num ['+steps+',prefix,bt,center]']
    lines+=['#print axioms actual_closed_expander','end','end '+ns]
    (here/'four_mesh'/(name+'.lean')).write_bytes(('\n'.join(lines).replace('prefix','fixedDuration')+'\n').encode())



"""Write the checked real return-map interfaces for the four different profiles."""
import json
from pathlib import Path
from fractions import Fraction as Q
from layout import here,profiles
from mesh_blocks import vec
rows=json.loads((here/'four_root_bounds.json').read_bytes())
def matrix(rows):return '!['+','.join('!['+','.join(f'({v})' for v in r)+']' for r in rows)+']'
for i,(exp,turn) in enumerate(zip([30,32,35,36],[1,-1,2,-2])):
    z=rows[i]
    data=json.loads((here/f'profile{i}_{exp}_end.json').read_bytes())
    origin=json.loads((profiles/f'profile{i}.json').read_bytes())
    m=data['wide'];c=data['center']
    name=f'AxisRootProfile{i}'
    nspace='ClosedSimilarity.AxisReturn.'+name
    b='('+str(Q(z['preconditioner_norm'])/3)+')'
    defect='('+str(Q(z['preconditioner_defect'])/3)+')'
    lines=['import SolitonClassification.AxisTerminalBoxes','import Mathlib.Analysis.Real.Pi.Bounds',
           'noncomputable section','namespace '+nspace,
           'open Set Metric SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution',
           'open SolitonClassification.Reflected (Box BoxContains boxFn mesh)',
           'open Sixfold (basis matrixOp)','open MatrixCertificate (near jacBall)',
           'set_option backward.isDefEq.respectTransparency false','set_option maxHeartbeats 2000000',
           'def center : Triple := !['+','.join(origin['parameters'])+']',
           f'def radius : ℝ := 1/2^{exp}',f'def winding : ℤ := {turn}',
           'def refQ : Fin 3 → Fin 3 → ℚ := '+matrix(z['matrix']),
           'def P : Fin 3 → Fin 3 → ℝ := '+matrix(z['inverse']),
           'def R (i j : Fin 3) : ℝ := (refQ i j:ℝ)',
           'def centerEnd : Box := '+vec(c['end']),'def stateEnd : Box := '+vec(m['end']),
           'def dEnd : Box := '+vec(m['variation'][0]),'def kEnd : Box := '+vec(m['variation'][1]),
           'def eps : ℝ := '+z['center_residual'],'def eQ : ℚ := '+z['max_matrix_entry_error'],
           'theorem concrete_entries : ∀i j,near (jacBall stateEnd dEnd kEnd i j) (refQ i j) eQ := by decide +kernel',
           'theorem center_residual (hc : BoxContains centerEnd (rotatingTrajectory (seed center) (center 2))) :',
           '    ∀i : Fin 3,|residual ((winding:ℝ)*Real.pi) center i|≤eps := by',
           '  let z := rotatingTrajectory (seed center) (center 2)',
           '  have v := hc 1;have q := hc 3;have a := hc 5',
           '  change (boxFn centerEnd 1).Contains mesh (z 1) at v',
           '  change (boxFn centerEnd 3).Contains mesh (z 3) at q',
           '  change (boxFn centerEnd 5).Contains mesh (z 5) at a',
           '  norm_num [boxFn,centerEnd,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at v q a',
           '  intro i;fin_cases i',
           '  · change |8*z 1|≤eps;rw [abs_le];norm_num [eps];constructor <;> linarith',
           '  · change |z 3|≤eps;rw [abs_le];norm_num [eps];constructor <;> linarith',
           '  · change |z 5-(winding:ℝ)*Real.pi|≤eps;rw [abs_le];norm_num [eps,winding];constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]',
           'def conclusion : Prop := ∃u∈closedBall center radius,residual ((winding:ℝ)*Real.pi) u=0 ∧',
           '    (∀w∈closedBall center radius,residual ((winding:ℝ)*Real.pi) w=0 → w=u) ∧',
           '    IsClosedRotatingProfile (seed u) (2*u 2) ∧',
           '    (∫s in 0..(2*u 2),rotatingK (seed u) s)=(winding:ℝ)*(2*Real.pi) ∧',
           '    ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution (2*u 2) X Y ∧',
           '      (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧',
           '      (∀t,(∫s in 0..(2*u 2),curveSpeed (X t) (Y t) s)=dilationScale t*(2*u 2))',
           'theorem root_from_terminal_boxes',
           '    (tube : ∀u∈closedBall center radius,∀s∈Icc 0 (u 2),outerTubeMargin (rotatingTrajectory (seed u) s) (1/100))',
           '    (hc : BoxContains centerEnd (rotatingTrajectory (seed center) (center 2)))',
           '    (hb : ∀u∈closedBall center radius,BoxContains stateEnd (rotatingTrajectory (seed u) (u 2)))',
           '    (hd : ∀u∈closedBall center radius,BoxContains dEnd (column u (basis 0) (u 2)))',
           '    (hk : ∀u∈closedBall center radius,BoxContains kEnd (column u (basis 1) (u 2))) : conclusion := by',
           '  apply MatrixCertificate.root winding center radius eps '+defect+' (eQ:ℝ) '+b+' P R',
           '  · norm_num [radius]','  · norm_num [eps]','  · norm_num','  · norm_num [eQ]','  · norm_num',
           '  · intro i j;fin_cases i <;> fin_cases j <;> norm_num [P]',
           '  · intro i j;fin_cases i <;> fin_cases j <;> norm_num (config := {decide:=true}) [P,R,refQ,matrixOp,basis,Pi.single_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]',
           '  · norm_num [eQ]','  · norm_num [eps,radius]',
           '  · intro u hu',
           '    have e := (norm_le_pi_norm (u-center) 2).trans (show ‖u-center‖≤radius by simpa [Metric.mem_closedBall,dist_eq_norm] using hu)',
           '    change |u 2-center 2|≤radius at e','    have l := (abs_le.mp e).1',
           '    rw [show center 2='+origin['parameters'][2]+' by rfl] at l','    norm_num [radius] at l;linarith',
           '  · exact tube','  · exact center_residual hc',
           '  · intro u hu i j;exact MatrixCertificate.near_sound (MatrixCertificate.jacBall_sound u (hb u hu) (hd u hu) (hk u hu) i j) (concrete_entries i j)',
           '#print axioms concrete_entries','#print axioms root_from_terminal_boxes','end '+nspace]
    (here/(name+'.lean')).write_bytes(('\n'.join(lines)+'\n').encode())


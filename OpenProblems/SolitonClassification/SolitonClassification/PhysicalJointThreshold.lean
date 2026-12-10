import SolitonClassification.PhysicalJointForceTest

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

/-- The joint test and the sharp fourth moment give a strict sign directly
on once-turning immersed curves up to normalized bending defect 47. -/
theorem joint_bending_one_turn_strict (c : ClosedFrenetCurve)
    (turning : (∫s in 0..c.period,c.curvature s)=2*Real.pi)
    (above : 4*Real.pi^2<2*c.energy*c.period)
    (below : 2*c.energy*c.period≤4*Real.pi^2+47) :
    c.energy*(∫s in 0..c.period,c.curvature s*c.force s)<c.period*c.dissipation := by
  by_contra! bad
  let L := c.period
  let B := 2*c.energy
  let μ := 2*Real.pi/L
  let u := fun s => c.curvature s-μ
  let V := ∫s in 0..L,u s^2
  let I₃ := ∫s in 0..L,u s^3
  let I₄ := ∫s in 0..L,u s^4
  let J := ∫s in 0..L,c.curvature s*c.force s
  let C := ∫s in 0..L,c.curvature s^3
  let Q := c.curvatureGradientSquare
  let P := L*μ^2
  have lp : 0<L := c.period_pos
  have mp : 0<μ := by dsimp [μ];positivity
  have pp : 0≤P := by dsimp [P];positivity
  have turn : L*μ=2*Real.pi := by dsimp [μ];field_simp
  have turn2 : (L*μ)^2=4*Real.pi^2 := by rw [turn];ring
  change 4*Real.pi^2<B*L at above
  change B*L≤4*Real.pi^2+47 at below
  have mean := turning.trans turn.symm
  obtain ⟨avg,m2,m3,m4⟩ := BendingSublevel.centered_moments c.curvature_continuous mean
  change (∫s in 0..L,u s)=0 at avg
  change (∫s in 0..L,c.curvature s^2)=L*μ^2+V at m2
  change C=L*μ^3+3*μ*V+I₃ at m3
  change (∫s in 0..L,c.curvature s^4)=L*μ^4+6*μ^2*V+4*μ*I₃+I₄ at m4
  have bend : B=P+V := by
    change 2*((∫s in 0..L,c.curvature s^2)/2)=L*μ^2+V
    linarith only [m2]
  have piden : L*P=4*Real.pi^2 := by dsimp only [P];linarith only [turn2]
  rw [bend] at above below
  have vp : 0<V := pos_of_mul_pos_right (show 0<L*V by linarith only [above,piden]) lp.le
  have cap : V≤2*P := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    have pi2 : 9<Real.pi^2 := by nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-3)]
    linarith only [pi2,below,piden]
  have joint:=c.physical_joint_force_test μ mean bad
  let X:=4*L*(2*μ*C-J)-B*(4*P-B)
  have fid : c.energy/(2*c.period)=B/(4*L) := by dsimp [B,L];ring
  dsimp only at joint
  rw [fid] at joint
  rw [mul_assoc 4 c.period (μ^2),mul_assoc 8 c.period (μ^2)] at joint
  change (2*μ*C-J-(B/(4*L))*(4*P-B))^2≤(8*P+B)*((B/(4*L))^2*B) at joint
  have xl : 4*L*(2*μ*C-J-(B/(4*L))*(4*P-B))=X := by dsimp [X];field_simp
  have sq : X^2≤(P+V)^3*(9*P+V) := by
    rw [←xl,mul_pow]
    calc
      _ ≤ (4*L)^2*((8*P+B)*((B/(4*L))^2*B)) := mul_le_mul_of_nonneg_left joint (sq_nonneg _)
      _ = _ := by rw [bend];field_simp;ring
  have xu := ClosedSimilarity.OneTurnThreshold.joint_scaled pp vp.le cap sq
  have jid:=c.curvature_gradient_identity
  change Q=(∫s in 0..L,c.curvature s^4)/2-J at jid
  rw [m4] at jid
  have xeq : X=4*L*(Q-I₄/2+3*μ^2*V+(3/2)*L*μ^4)-(P+V)*(3*P-V) := by
    dsimp only [X]
    rw [bend,m3,jid]
    ring
  rw [xeq] at xu
  have quart : Q+6/5*μ^2*V≤I₄/2 := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    dsimp only [P] at xu
    linarith only [xu]
  have qpos : 0<Q := BendingSublevel.positive_gradient_of_variance c μ avg vp
  have gn:=BendingSublevel.curvature_fourth_moment c μ avg
  change 3*I₄^2≤V^3*Q at gn
  have low : 2*(Q+6/5*μ^2*V)≤I₄ := by linarith only [quart]
  have pos : 0≤2*(Q+6/5*μ^2*V) := by positivity
  have ls := sq_le_sq' (by linarith only [low,pos] : -I₄≤2*(Q+6/5*μ^2*V)) low
  have nec : 48*(6/5)*μ^2*(V*Q)≤V^2*(V*Q) := by
    nlinarith only [gn,ls,sq_nonneg (Q-(6/5)*μ^2*V)]
  have gap := le_of_mul_le_mul_right nec (mul_pos vp qpos)
  have vcap : V≤(15/2)*μ := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    linarith only [below,piden,turn,Real.pi_gt_d2]
  have v2:=sq_le_sq' (by linarith only [vp,mp] : -((15/2)*μ)≤V) vcap
  nlinarith only [gap,v2,sq_pos_of_pos mp]

end ClosedSimilarity.LowBending.ClosedFrenetCurve
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.joint_bending_one_turn_strict

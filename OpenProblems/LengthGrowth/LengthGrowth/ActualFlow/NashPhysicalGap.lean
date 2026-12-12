import LengthGrowth.ActualFlow.NashCoercivity
import LengthGrowth.ActualFlow.NashProjection

noncomputable section
open LengthGrowth.NashConstants
section
open MeasureTheory Set
namespace LengthGrowth.ClosedFrenetCurve

/-- Quantitative form of the nonzero-turn sign inequality on a physical slice. -/
theorem deficit_bending_gap (c : ClosedFrenetCurve) {n : ℝ} (hn : 1 ≤ n^2)
    (turning : (∫s in 0..c.period,c.curvature s)=2*Real.pi*n)
    (above : (2*Real.pi*n)^2<2*c.energy*c.period)
    (below : 2*c.energy*c.period≤(2*Real.pi*n)^2+allowance n) :
    (2*Real.pi*n)^4/1000*(2*c.energy*c.period-(2*Real.pi*n)^2) ≤
      c.period^4*(c.period*c.dissipation-c.energy*(∫s in 0..c.period,c.curvature s*c.force s)) := by
  let L := c.period
  let B := 2*c.energy
  let μ := 2*Real.pi*n/L
  let u := fun s => c.curvature s-μ
  let V := ∫s in 0..L,u s^2
  let I₃ := ∫s in 0..L,u s^3
  let I₄ := ∫s in 0..L,u s^4
  let J := ∫s in 0..L,c.curvature s*c.force s
  let C := ∫s in 0..L,c.curvature s^3
  let Q := c.curvatureGradientSquare
  let P := L*μ^2
  have lp : 0<L := c.period_pos
  have pp : 0≤P := by dsimp [P];positivity
  have turn : L*μ=2*Real.pi*n := by dsimp [μ];field_simp
  have turn2 : (L*μ)^2=(2*Real.pi*n)^2 := by rw [turn]
  change (2*Real.pi*n)^2<B*L at above
  change B*L≤(2*Real.pi*n)^2+allowance n at below
  have mean := turning.trans turn.symm
  obtain ⟨avg,m2,m3,m4⟩ := BendingSublevel.centered_moments c.curvature_continuous mean
  change (∫s in 0..L,u s)=0 at avg
  change (∫s in 0..L,c.curvature s^2)=L*μ^2+V at m2
  change C=L*μ^3+3*μ*V+I₃ at m3
  change (∫s in 0..L,c.curvature s^4)=L*μ^4+6*μ^2*V+4*μ*I₃+I₄ at m4
  have bend : B=P+V := by
    change 2*((∫s in 0..L,c.curvature s^2)/2)=L*μ^2+V
    linarith only [m2]
  have piden : L*P=(2*Real.pi*n)^2 := by dsimp only [P];linarith only [turn2]
  rw [bend] at above below
  have vp : 0<V := pos_of_mul_pos_right (show 0<L*V by linarith only [above,piden]) lp.le
  have cap : V≤2*P := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    linarith only [below,piden,allowance_upper hn]
  let Y := L*(L*c.dissipation-c.energy*J)
  have joint:=c.joint_force_projection μ mean
  let X:=4*L*(2*μ*C-J)-B*(4*P-B)
  have fid : c.energy/(2*c.period)=B/(4*L) := by dsimp [B,L];ring
  dsimp only at joint
  rw [fid] at joint
  rw [mul_assoc 4 c.period (μ^2),mul_assoc 8 c.period (μ^2)] at joint
  change (2*μ*C-J-(B/(4*L))*(4*P-B))^2≤(8*P+B)*((B/(4*L))^2*B+
      (L*c.dissipation-c.energy*J)/L) at joint
  have xl : 4*L*(2*μ*C-J-(B/(4*L))*(4*P-B))=X := by dsimp [X];field_simp
  have sq : X^2≤(P+V)^3*(9*P+V)+16*(9*P+V)*Y := by
    rw [←xl,mul_pow]
    calc
      _ ≤ (4*L)^2*((8*P+B)*((B/(4*L))^2*B+(L*c.dissipation-c.energy*J)/L)) :=
        mul_le_mul_of_nonneg_left joint (sq_nonneg _)
      _ = _ := by rw [bend];dsimp only [Y];field_simp;ring
  have jid:=c.curvature_gradient_identity
  change Q=(∫s in 0..L,c.curvature s^4)/2-J at jid
  rw [m4] at jid
  have xeq : X=4*L*(Q-I₄/2+3*μ^2*V+(3/2)*L*μ^4)-(P+V)*(3*P-V) := by
    dsimp only [X]
    rw [bend,m3,jid]
    ring
  have du (s : ℝ) : HasDerivAt u (c.curvature₁ s) s := (c.curvature_deriv s).sub_const μ
  have pu : Function.Periodic u L := fun s => congrArg (fun x=>x-μ) (c.curvature_periodic s)
  have gnash := BendingSublevel.periodic_moment_deficit lp du c.curvature₁_continuous
    pu c.curvature₁_periodic avg vp
  have i4 : 0≤I₄ := intervalIntegral.integral_nonneg_of_forall lp.le (fun s=>by positivity)
  have dcap : L*V≤allowance n := by linarith only [piden,below]
  have lower := deficit_lower (z:=L*I₄/V^2) (by positivity) dcap gnash
  have qlow : -(487/400)*P*V≤L*(Q-I₄/2) := by
    rw [←piden] at lower
    change -(487/400)*(L*P) ≤ L^2*Q/V-L*V*(L*I₄/V^2)/2 at lower
    field_simp at lower
    linarith only [lower]
  have xl' : 3*P^2+513/100*P*V+V^2≤X := by
    rw [xeq]
    dsimp only [P] at qlow ⊢
    linarith only [qlow]
  have ylow:=deficit_projection_gain pp vp cap xl' sq
  have d : B*L-(2*Real.pi*n)^2=L*V := by rw [bend,←piden];ring
  change (2*Real.pi*n)^4/1000*(B*L-(2*Real.pi*n)^2)≤L^4*(L*c.dissipation-c.energy*J)
  rw [d,show (2*Real.pi*n)^4=(L*P)^2 by rw [piden];ring]
  dsimp only [Y] at ylow
  linarith only [mul_le_mul_of_nonneg_left ylow (show 0≤L^3 by positivity)]

end LengthGrowth.ClosedFrenetCurve
end
#print axioms LengthGrowth.ClosedFrenetCurve.deficit_bending_gap

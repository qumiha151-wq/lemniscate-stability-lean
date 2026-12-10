import SolitonClassification.OneTurnThreshold

noncomputable section
open MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

/-- On the true geometric rate cone, testing the force ball against
four times the signed mean minus curvature estimates the signed cubic
and the force-length derivative jointly. No virial bound is necessary. -/
theorem physical_joint_force_test (c : ClosedFrenetCurve) (μ : ℝ)
    (mean : (∫x in 0..c.period,c.curvature x)=c.period*μ)
    (rate : c.period*c.dissipation≤c.energy*(∫x in 0..c.period,c.curvature x*c.force x)) :
    let B:=2*c.energy
    let weight:=c.energy/(2*c.period)
    let J:=∫x in 0..c.period,c.curvature x*c.force x
    let C:=∫x in 0..c.period,c.curvature x^3
    (2*μ*C-J-weight*(4*c.period*μ^2-B))^2 ≤ (8*c.period*μ^2+B)*(weight^2*B) := by
  dsimp only
  let weight:=c.energy/(2*c.period)
  let g:=fun s=>4*μ-c.curvature s
  have hp:=c.period_pos
  have ck:=c.curvature_continuous
  have cf:=c.force_continuous
  have cg : Continuous g:=continuous_const.sub ck
  have eb : 2*weight*c.period=c.energy := by dsimp [weight];field_simp
  have eb' : (∫s in 0..c.period,c.curvature s^2)=2*c.energy := by unfold energy;ring
  have jrate : c.dissipation≤2*weight*(∫s in 0..c.period,c.curvature s*c.force s) := by
    apply le_of_mul_le_mul_left (a:=c.period) _ hp
    calc
      _ ≤ _ := rate
      _ = _ := by rw [←eb];ring
  have ball:=c.growthResidual_square
  change (∫s in 0..c.period,c.growthResidual s^2)=
    c.dissipation-2*weight*(∫s in 0..c.period,c.curvature s*c.force s)+weight^2*(2*c.energy) at ball
  have small : (∫s in 0..c.period,c.growthResidual s^2)≤weight^2*(2*c.energy) := by linarith only [jrate,ball]
  have gs : (∫s in 0..c.period,g s^2)=8*c.period*μ^2+2*c.energy := by
    calc
      _ = ∫s in 0..c.period,(4*μ)^2-(8*μ)*c.curvature s+c.curvature s^2 := by
        apply intervalIntegral.integral_congr;intro s _;dsimp [g];ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
          [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const,sub_zero,smul_eq_mul,mean,eb']
        ring
  have gp : (∫s in 0..c.period,g s*c.growthResidual s)=
      2*μ*(∫s in 0..c.period,c.curvature s^3)-(∫s in 0..c.period,c.curvature s*c.force s)-
      weight*(4*c.period*μ^2-2*c.energy) := by
    calc
      _ = ∫s in 0..c.period,(4*μ)*c.force s-c.curvature s*c.force s-
          (4*μ*weight)*c.curvature s+weight*c.curvature s^2 := by
        apply intervalIntegral.integral_congr;intro s _;dsimp [g,weight,growthResidual];ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
          [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
           mean,eb',c.bending_force_mean]
        ring
  have cs:=interval_integral_mul_sq_le cg c.growthResidual_continuous hp.le
  rw [gp,gs] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left small (by have := c.energy_pos; positivity))

end ClosedSimilarity.LowBending.ClosedFrenetCurve

namespace ClosedSimilarity.OneTurnThreshold

/-- Homogeneous form of the joint force-ball coefficient. -/
theorem joint_scaled {P V X : ℝ} (hp : 0≤P) (hv : 0≤V) (cap : V≤2*P)
    (h : X^2≤(P+V)^3*(9*P+V)) : X≤3*P^2+26/5*P*V+V^2 := by
  have a : 0≤80*P^2+76*P*V-40*V^2 := by
    nlinarith only [mul_nonneg hv (sub_nonneg.mpr cap),mul_nonneg hp (sub_nonneg.mpr cap),sq_nonneg P]
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans (by nlinarith only [mul_nonneg (mul_nonneg hp hv) a])

end ClosedSimilarity.OneTurnThreshold
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.physical_joint_force_test

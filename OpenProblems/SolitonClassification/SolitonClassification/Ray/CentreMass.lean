import SolitonClassification.Ray.IndexAsymptotic
import SolitonClassification.Limits.InflectionUnit

/-! # Exact evaluation of the clock mass by one semicircle integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem semicircle_left : (∫ x in (-1:ℝ)..0, √(1-x^2)) = π/4 := by
  have c : Continuous (fun x : ℝ => √(1-x^2)) := by fun_prop
  have y := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=0) (fun x : ℝ => √(1-x^2))
  simp only [neg_sq,neg_zero,neg_neg] at y
  have d := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.intervalIntegrable (-1) 0)
    (c.intervalIntegrable 0 1)
  rw [integral_sqrt_one_sub_sq,← y] at d
  linarith only [d]

theorem density_circle (t : ℝ) :
    density t = √2*√topHeight/2 * √(1-(γ*t+(-1))^2) := by
  have p := γ_pos
  have b : waveHeight t = topHeight*(1-(γ*t+(-1))^2) := by
    unfold topHeight waveHeight
    field_simp
    ring
  rw [density,b,Real.sqrt_mul (by norm_num),Real.sqrt_mul top_pos.le]
  ring

theorem center_mass : mass center = √2*√topHeight/2*(π/4)/γ := by
  have p := γ_pos
  unfold mass
  simp_rw [density_circle]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add
    (fun x : ℝ => √(1-x^2)) p.ne' (-1),mul_zero,zero_add,
    show γ*center+(-1)=0 by unfold center;field_simp;ring,semicircle_left,smul_eq_mul]
  ring

theorem mass_in_stress_units : 4*mass center/cycle/topHeight = kappaStar := by
  have u : √topHeight = 1/(3*omega0) := by
    have p := omega0_pos
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt top_pos.le,topHeight,← freq]
    field_simp
  have h := cycle_pos
  have y := omega0_pos
  rw [center_mass,u,topHeight,← kappa_value,← freq]
  field_simp

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.center_mass
#print axioms ClosedSimilarity.Limits.Ray.mass_in_stress_units

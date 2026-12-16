import PenalizedMigration.BasinOpen

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! On a period, control the two missing lower derivatives by integrating
from their zeros. No estimate of a Fourier tail is needed in this step. -/

def energy (D : ℝ → ℝ) := period⁻¹ * ∫ x in (0:ℝ)..period, (D x)^2

def cost : ℝ := 2 + period^3

theorem cost_ge : 1 ≤ cost := by
  unfold cost
  have := period_pos
  linarith [pow_pos this 3]

theorem energy_bound {D : ℝ → ℝ} (c : Continuous D) {a : ℝ}
    (b : ∀ x ∈ Icc 0 period, |D x| ≤ a) : energy D ≤ a^2 := by
  have k := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x => (D x)^2) (g:=fun _ => a^2) period_pos.le
    ((c.pow 2).intervalIntegrable ..) intervalIntegrable_const
    (fun x hx => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (D x)) (b x hx) 2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at k
  unfold energy
  exact (inv_mul_le_iff₀ period_pos).mpr k

theorem abs_bound {D : ℝ → ℝ} (c : Continuous D) {a : ℝ} (pos : 0<a)
    (b : energy D < a^2) : (∫ x in (0:ℝ)..period, |D x|) ≤ period*a := by
  have p := period_pos
  have e := (inv_mul_lt_iff₀ p).mp b
  have k := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x => 2*a*|D x|)
    (g:=fun x => a^2+(D x)^2) period_pos.le
    (((continuous_const (y:=2*a)).mul c.abs).intervalIntegrable ..)
    (((continuous_const (y:=a^2)).add (c.pow 2)).intervalIntegrable ..)
    (fun x _ => by nlinarith [sq_nonneg (a-|D x|),sq_abs (D x)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (g:=fun x => D x ^ 2) intervalIntegrable_const
    ((c.pow 2).intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at k
  apply le_of_mul_le_mul_left _ (show 0<2*a by positivity)
  linarith

theorem oscillation {F D : ℝ → ℝ} (d : ∀ x, HasDerivAt F (D x) x) (c : Continuous D)
    {x y : ℝ} (hx : x ∈ Icc 0 period) (hy : y ∈ Icc 0 period) :
    |F y-F x| ≤ ∫ u in (0:ℝ)..period, |D u| := by
  have ord {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ period) :
      |F b-F a| ≤ ∫ u in (0:ℝ)..period, |D u| := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => d t) (c.intervalIntegrable a b)]
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_interval ha hab hb
        (Eventually.of_forall (fun u => abs_nonneg (D u))) (c.abs.intervalIntegrable ..))
  rcases le_total x y with k|k
  · exact ord hx.1 k hy.2
  · rw [abs_sub_comm]
    exact ord hy.1 k hx.2

theorem from_bound {F D : ℝ → ℝ} (d : ∀ x, HasDerivAt F (D x) x) (c : Continuous D)
    {K : ℝ} (m : ∀ x ∈ Icc 0 period, |D x| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc 0 period) (hy : y ∈ Icc 0 period) :
    |F y-F x| ≤ period*K := by
  have i := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => K) period_pos.le
    (c.abs.intervalIntegrable ..) intervalIntegrable_const m
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at i
  exact (oscillation d c hx hy).trans i

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.energy_bound
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.abs_bound
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.oscillation
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.from_bound

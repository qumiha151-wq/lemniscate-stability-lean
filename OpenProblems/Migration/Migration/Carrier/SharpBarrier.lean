import Migration.Carrier.StationaryBarrier

/-! # The stationary cell saturates the barrier exactly -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem half_advance : step = 2 * X π := by
  have u : Function.Periodic tx π := fun s => by rw [tx,tx,k_step,neg_sq]
  unfold step X
  rw [two_mul,← intervalIntegral.integral_add_adjacent_intervals
    (tx_cont.intervalIntegrable 0 π) (tx_cont.intervalIntegrable π (π+π)),
    u.intervalIntegral_add_eq π 0,zero_add,two_mul]

theorem half_travel : distance π = √(2*stress) * X π := by
  let f (s : ℝ) := prim weight (heading s)
  have h := stress_pos
  have d (s : ℝ) (u : s ∈ Ioo 0 π) : HasDerivAt f (√(2*stress) * tx s) s := by
    apply ((prim_d weight_cont (heading s)).comp s (heading_d s)).congr_deriv
    rw [weight,heading_cos,tx,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (k_first u).le]
    have k : 0 < √(2*stress) := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2*stress),mul_assoc]
  have c : Continuous f := (prim_cont weight_cont).comp heading_smooth.continuous
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le c.continuousOn d
    ((continuous_const.mul tx_cont).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  simpa only [f,heading_zero,heading_pi,distance,X] using e.symm

theorem sharp : barrier π = stress * step^2 := by
  rw [barrier,half_travel,half_advance,mul_pow,Real.sq_sqrt (mul_pos two_pos stress_pos).le]
  ring

theorem initial_sharp (V : Jet) : V.bend 0 * step = barrier (width (V.angle 0)) := by
  rw [V.angle_zero,width_wave,V.initial_energy,sharp]
  ring

theorem ground_below (V : Jet) (h : V.Negative Jet.ground) (j : V.jump < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), width (V.angle t) < π ∧ V.bend t * step < barrier π := by
  filter_upwards [V.one_side h j] with t q
  refine ⟨q.2.2.2.2.1,?_⟩
  rw [← width_wave,← V.angle_zero,← initial_sharp]
  exact mul_lt_mul_of_pos_right q.2.2.2.2.2 step_pos

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.sharp
#print axioms MigrationGeometry.Carrier.ground_below

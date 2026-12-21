import Migration.Carrier.WaveTangent

/-! # Strict advance even at the two vertical tangents -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def X (s : ℝ) := ∫ t in (0:ℝ)..s, tx t
def Y (s : ℝ) := -k s/stress
def step := X (2*π)
def drift := step/(2*π)

theorem tx_cont : Continuous tx := (k_cont.pow 2).div_const _
theorem ty_cont : Continuous ty := p_cont.neg.div_const _

theorem X_d (s : ℝ) : HasDerivAt X (tx s) s :=
  intervalIntegral.integral_hasDerivAt_right (tx_cont.intervalIntegrable _ _)
    (tx_cont.stronglyMeasurableAtFilter _ _) tx_cont.continuousAt

theorem Y_d (s : ℝ) : HasDerivAt Y (ty s) s := (k_d s).neg.div_const _

@[simp] theorem X_zero : X 0 = 0 := intervalIntegral.integral_same
@[simp] theorem Y_zero : Y 0 = 0 := by simp [Y]

theorem X_step (s : ℝ) : X (s+2*π) = X s + step := by
  unfold step X
  rw [← intervalIntegral.integral_add_adjacent_intervals (tx_cont.intervalIntegrable 0 s)
    (tx_cont.intervalIntegrable s (s+2*π)),tx_period.intervalIntegral_add_eq _ 0,zero_add]

theorem Y_period : Function.Periodic Y (2*π) := fun s => by rw [Y,Y,k_period s]

theorem tx_nonneg (s : ℝ) : 0 ≤ tx s :=
  div_nonneg (sq_nonneg _) (mul_pos two_pos stress_pos).le

theorem X_strict : StrictMono X := by
  have m : Monotone X := monotone_of_deriv_nonneg (fun s => (X_d s).differentiableAt)
    (fun s => by rw [(X_d s).deriv]; exact tx_nonneg _)
  intro a b h
  refine (m h.le).lt_of_ne fun e => ?_
  have z (s) (hs : s ∈ Ioo a b) : k s = 0 := by
    have u : X =ᶠ[𝓝 s] fun _ => X a := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact m.eq_of_ge_of_le e hy.1.le hy.2.le
    have v := u.deriv_eq
    rw [(X_d s).deriv,deriv_const',tx,div_eq_zero_iff] at v
    exact sq_eq_zero_iff.mp (v.resolve_right (mul_pos two_pos stress_pos).ne')
  obtain ⟨s,g,l⟩ := exists_between h
  have u : k =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [Ioo_mem_nhds g l] with y hy
    exact z y hy
  have v := u.deriv_eq
  rw [(k_d s).deriv,deriv_const'] at v
  have a₁ := stress_law s
  rw [z s ⟨g,l⟩,v] at a₁
  nlinarith [sq_pos_of_pos stress_pos]

theorem step_pos : 0 < step := X_zero ▸ X_strict (mul_pos two_pos pi_pos)
theorem drift_pos : 0 < drift := div_pos step_pos (mul_pos two_pos pi_pos)

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.X_strict
#print axioms MigrationGeometry.Carrier.X_step
#print axioms MigrationGeometry.Carrier.drift_pos

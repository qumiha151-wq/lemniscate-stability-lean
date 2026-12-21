import Migration.Carrier.WavePhase

/-! # A sign-changing free elastica with exactly two simple zeros per period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def k (s : ℝ) := 2*frequency*sin (phase s)
def p (s : ℝ) := stress*cos (phase s)*gear (phase s)

theorem k_d (s : ℝ) : HasDerivAt k (p s) s := by
  apply ((phase_d s).sin.const_mul (2*frequency)).congr_deriv
  unfold p stress
  ring

theorem p_d (s : ℝ) : HasDerivAt p (-(k s)^3/2) s := by
  have g := (gear_d (phase s)).comp s (phase_d s)
  have a := gear_pos (phase s)
  apply ((((phase_d s).cos.const_mul stress).mul g)).congr_deriv
  simp only [Function.comp_apply]
  rw [div_mul_eq_mul_div,← mul_assoc (sin _ * cos _),mul_div_cancel_right₀ _ a.ne']
  unfold stress k
  linear_combination -2*frequency^3*sin (phase s) * (gear_sq (phase s)) +
    2*frequency^3*sin (phase s) * (sin_sq_add_cos_sq (phase s))

theorem stress_law (s : ℝ) : (p s)^2 + (k s)^4/4 = stress^2 := by
  unfold p stress k
  rw [mul_pow,gear_sq]
  linear_combination 4*frequency^4*(1+(sin (phase s))^2)*(sin_sq_add_cos_sq (phase s))

@[simp] theorem k_zero : k 0 = 0 := by simp [k]
@[simp] theorem p_zero : p 0 = stress := by simp [p,gear]

theorem k_step (s : ℝ) : k (s+π) = -k s := by simp [k,phase_step]
theorem p_step (s : ℝ) : p (s+π) = -p s := by simp [p,phase_step,gear]

@[simp] theorem k_pi : k π = 0 := by simpa only [zero_add,k_zero,neg_zero] using k_step 0
@[simp] theorem p_pi : p π = -stress := by simpa only [zero_add,p_zero] using p_step 0

theorem k_period : Function.Periodic k (2*π) := by
  intro s
  rw [two_mul,← add_assoc,k_step,k_step,neg_neg]

theorem p_period : Function.Periodic p (2*π) := by
  intro s
  rw [two_mul,← add_assoc,p_step,p_step,neg_neg]

theorem k_first {s : ℝ} (h : s ∈ Ioo 0 π) : 0 < k s :=
  mul_pos (mul_pos two_pos frequency_pos)
    (sin_pos_of_pos_of_lt_pi (phase_first h).1 (phase_first h).2)

theorem k_second {s : ℝ} (h : s ∈ Ioo π (2*π)) : k s < 0 := by
  have a := k_first (s := s-π) ⟨by linarith [h.1],by linarith [h.2]⟩
  have v := k_step (s-π)
  rw [sub_add_cancel] at v
  exact v.trans_lt (neg_neg_of_pos a)

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.k_d
#print axioms MigrationGeometry.Carrier.p_d
#print axioms MigrationGeometry.Carrier.stress_law
#print axioms MigrationGeometry.Carrier.k_first
#print axioms MigrationGeometry.Carrier.k_second

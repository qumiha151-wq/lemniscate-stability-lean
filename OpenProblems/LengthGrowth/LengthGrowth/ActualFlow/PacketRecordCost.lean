import LengthGrowth.ActualFlow.StressDirectionalPrimitives

noncomputable section
open MeasureTheory
namespace LengthGrowth.StressPhase

private theorem constant_from_zero_deriv {f : ℝ → ℝ} (d : ∀ x, HasDerivAt f 0 x) (s : ℝ) :
    f s = f 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun x _ => d x) (continuous_const.intervalIntegrable (μ := volume) 0 s)
  exact sub_eq_zero.mp (show f s - f 0 = 0 by simpa using h.symm)

/-- On parts satisfying the constrained-elastica equation the unconstrained
normal force has a positive curvature correlation. The estimate tolerates
controlled connector errors in both full-period averages. -/
theorem packet_record_growth {b c d t ε : ℝ} (bpos : 0 < b) (load : 0 < t)
    (small : t ≤ b / 8) (correlation : t * b - ε ≤ c)
    (dissipation : d ≤ t^2 * b + ε) (error : (b / 2 + 1) * ε < t * b^2 / 4) :
    0 < b / 2 * c - d := by
  have main := mul_le_mul_of_nonneg_right small (show 0 ≤ t * b by positivity)
  have gain := mul_le_mul_of_nonneg_left correlation (show 0 ≤ b / 2 by positivity)
  nlinarith only [main, gain, dissipation, error, mul_pos load (sq_pos_of_pos bpos)]

/-- A periodically repeated zero-index cell can be dilated to have unit
energy. Relative diameter, the normalized force and the instantaneous sign
of product growth are unchanged by this simultaneous cover and dilation. -/
theorem energy_one_cover {p E K D c q : ℝ} (ep : 0 < E) (pp : 0 < p) (qp : 0 < q) :
    let a := q * E
    q * E / a = 1 ∧
      a * K / (a * q * p) = K / (q * p) ∧
      (q * D / a^5) * (a*q*p)^2 / (8 * (q*E/a)^3) = D*p^2/(8*E^3) ∧
      (q*E/a) * (q*c/a^3) - (a*q*p) * (q*D/a^5) =
        (q^2/a^4) * (E*c-p*D) := by
  dsimp only
  constructor
  · field_simp [ep.ne', qp.ne']
  constructor
  · field_simp [ep.ne', pp.ne', qp.ne']
  constructor <;> field_simp [ep.ne', pp.ne', qp.ne']

/-- The scalar oscillator's first integral for unit initial amplitude. -/
theorem packet_first_integral {k p : ℝ → ℝ} {t : ℝ}
    (dk : ∀ s, HasDerivAt k (p s) s) (dp : ∀ s, HasDerivAt p (t*k s-k s^3/2) s)
    (k0 : k 0 = 1) (p0 : p 0 = 0) (s : ℝ) :
    p s ^ 2 = (1-k s^2)*((1+k s^2)/4-t) := by
  have law (x : ℝ) : HasDerivAt (fun u => p u ^ 2 + k u ^ 4 / 4 - t*k u^2) 0 x := by
    apply ((((dp x).pow 2).add (((dk x).pow 4).div_const 4)).sub (((dk x).pow 2).const_mul t)).congr_deriv
    ring
  have h := constant_from_zero_deriv law s
  change p s ^ 2 + k s ^ 4 / 4 - t * k s^2 = p 0 ^ 2 + k 0 ^ 4 / 4 - t * k 0^2 at h
  rw [k0, p0] at h
  linarith only [h]

/-- Projection of the constrained stress onto any fixed ambient axis. -/
theorem packet_stress_constant {k p u v : ℝ → ℝ} {t : ℝ}
    (dk : ∀ s, HasDerivAt k (p s) s) (dp : ∀ s, HasDerivAt p (t*k s-k s^3/2) s)
    (du : ∀ s, HasDerivAt u (k s*v s) s) (dv : ∀ s, HasDerivAt v (-k s*u s) s)
    (k0 : k 0 = 1) (p0 : p 0 = 0) (s : ℝ) :
    (k s^2/2-t)*u s+p s*v s=(1/2-t)*u 0 := by
  have law (x : ℝ) : HasDerivAt (fun a => k a^2/2*u a+p a*v a-t*u a) 0 x := by
    apply ((numerator_derivative (dk x) (dp x) (du x) (dv x)).sub ((du x).const_mul t)).congr_deriv
    ring
  have h := constant_from_zero_deriv law s
  change k s^2/2*u s+p s*v s-t*u s=k 0^2/2*u 0+p 0*v 0-t*u 0 at h
  rw [k0, p0] at h
  linarith only [h]

end LengthGrowth.StressPhase
#print axioms LengthGrowth.StressPhase.packet_record_growth
#print axioms LengthGrowth.StressPhase.energy_one_cover
#print axioms LengthGrowth.StressPhase.packet_first_integral
#print axioms LengthGrowth.StressPhase.packet_stress_constant

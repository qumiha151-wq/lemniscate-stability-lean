import SolitonClassification.Limits.MinimumPeriod

/-! # Bending energy as the flux of the measured stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


def density (t : ℝ) := z.K t^2/2
def primitive (t : ℝ) := ∫ s in (0:ℝ)..t, z.density s

theorem flux (t : ℝ) : z.density t=inner ℝ (z.T t) (z.W t) := by
  have i : z.T t*conj (z.T t)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,z.unit,one_pow,Complex.ofReal_one]
  rw [Complex.inner,W,mul_assoc,i,mul_one,density,pow_two]
  simp [Complex.mul_re,sq]

theorem density_nn (t : ℝ) : 0≤z.density t := div_nonneg (sq_nonneg _) (by norm_num)

theorem density_le (t : ℝ) : ‖z.density t‖ ≤ z.w t := by
  rw [z.flux]
  exact (norm_inner_le_norm _ _).trans (by rw [z.unit,one_mul];exact le_rfl)

theorem density_c : Continuous z.density := (z.K_c.pow 2).div_const 2
theorem primitive_d (t : ℝ) : HasDerivAt z.primitive (z.density t) t :=
  intervalIntegral.integral_hasDerivAt_right (z.density_c.intervalIntegrable _ _)
    (z.density_c.stronglyMeasurableAtFilter _ _) z.density_c.continuousAt

theorem monotone : Monotone z.primitive :=
  monotone_of_deriv_nonneg (fun t => (z.primitive_d t).differentiableAt) (fun t => by
    rw [(z.primitive_d t).deriv]
    exact z.density_nn t)

theorem primitive_zero : z.primitive 0=0 := by simp [primitive]

theorem approx (W : ℂ) (t : ℝ) :
    ‖z.density t-inner ℝ (z.T t) W‖ ≤ ‖z.W t-W‖ := by
  rw [z.flux,←inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (by rw [z.unit,one_mul])

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.flux
#print axioms ClosedSimilarity.Limits.Motion.approx

import SolitonClassification.Limits.ProjectionLaw
import SolitonClassification.Limits.StressMagnitude

/-! # The slow variables of an actual closed immersion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


def slow : Motion where
  h := p.A^2
  hp := sq_pos_of_pos p.Ap
  D := p.D
  Y t := p.X (p.arcAt t)/p.A
  T t := p.T (p.arcAt t)
  K t := p.c.k (p.arcAt t)/p.A
  J t := p.c.v (p.arcAt t)/p.A^2
  F t := p.c.force (p.arcAt t)/p.A
  unit t := p.c.lowBendingCurve.tangent_unit _
  dY t := by
    apply (((p.c.lowBendingCurve.curve_deriv _).scomp t (p.arcAt_d t)).div_const (p.A:ℂ)).congr_deriv
    rw [Complex.real_smul,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.Ap.ne')]
    rfl
  dT t := by
    apply ((p.c.lowBendingCurve.tangent_deriv _).scomp t (p.arcAt_d t)).congr_deriv
    rw [Complex.ofReal_pow,Complex.ofReal_div,Complex.real_smul]
    change (p.A:ℂ)*((p.c.k (p.arcAt t):ℂ)*(Complex.I*p.T (p.arcAt t)))=_
    field_simp [Complex.ofReal_ne_zero.mpr p.Ap.ne']
  dK t := by
    apply (((p.c.dk _).comp t (p.arcAt_d t)).div_const p.A).congr_deriv
    field_simp [p.Ap]
  dJ t := by
    apply (((p.c.dv _).comp t (p.arcAt_d t)).div_const (p.A^2)).congr_deriv
    rw [ClosedUnitFrenetCurve.force]
    field_simp [p.Ap]
    ring
  project t := p.scaled_projection _

theorem slow_size (t : ℝ) : p.slow.w t=stress p.c (p.arcAt t)/p.A^2 := by
  apply (sq_eq_sq₀ (p.slow.w_nn _) (show 0 ≤ stress p.c (p.arcAt t)/p.A^2
    from div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))).mp
  rw [p.slow.w_sq,div_pow (stress p.c _),Decay.stress_sq]
  dsimp only [slow,Decay.S]
  field_simp [p.Ap]

theorem slow_unit (t : ℝ) : p.slow.w t ≤ 1 := by
  rw [p.slow_size,div_le_iff₀ (sq_pos_of_pos p.Ap),one_mul,p.A_sq]
  exact p.peak _

theorem slow_peak : p.slow.w 0=1 := by
  rw [p.slow_size,arcAt,mul_zero,add_zero,p.A_sq]
  exact div_self p.Hp.ne'

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.slow_size
#print axioms ClosedSimilarity.Limits.Profile.slow_peak

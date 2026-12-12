import LengthGrowth.ActualFlow.ArcExpand
import LengthGrowth.ActualFlow.ShortCircleEnds

/-! The position observable of the unmodified front is its tangential projection. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace LengthGrowth.RotatingFront.Rows.Join

theorem tangent_phase (a : Profile) (R x : ℝ) :
    (a.direction x * conj (a.direction R)).re = Real.cos (phase R a.k x) := by
  have hc : Continuous a.k := continuous_iff_continuousAt.mpr fun s => (a.dk s).continuousAt
  have he : phase R a.k x = (∫ s in (0:ℝ)..R, a.k s) - ∫ s in (0:ℝ)..x, a.k s := by
    rw [phase, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x R)]
    ring
  rw [he, Real.cos_sub]
  simp [Profile.direction, Complex.exp_re, Complex.exp_im]
  ring

theorem position_projection {a : Profile} (h : Matching.Front a) (R : ℝ) :
    position R a.k = (a.place R * conj (a.direction R)).re := by
  have hc : Continuous a.k := continuous_iff_continuousAt.mpr fun s => (a.dk s).continuousAt
  have d (s : ℝ) : HasDerivAt (fun x => (a.place x * conj (a.direction R)).re)
      (Real.cos (phase R a.k s)) s := by
    rw [← tangent_phase]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((a.place_deriv s).mul_const (conj (a.direction R)))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((Real.continuous_cos.comp (phase_cont R hc)).intervalIntegrable 0 R)
  simpa only [position, a.place_zero h, zero_mul, Complex.zero_re, sub_zero] using e

theorem position_decay {a : Profile} (h : Matching.Front a) {R : ℝ} (hR : 112 ≤ R) :
    |position R a.k| ≤ (8/10^10) * Real.exp (-(R-112)/8) := by
  have proj : ((a.place R + Complex.I * a.direction R) * conj (a.direction R)).re =
      (a.place R * conj (a.direction R)).re := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [position_projection h, ← proj]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, a.direction_norm, mul_one]
  exact a.circle_right h hR

#print axioms tangent_phase
#print axioms position_projection
#print axioms position_decay

end LengthGrowth.RotatingFront.Rows.Join

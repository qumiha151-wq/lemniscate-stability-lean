import SolitonClassification.Limits.CircleResonance

/-! # Integrate the two remaining modes over a full return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased
variable {q L : ℝ} {D : ℝ → State} (a : LinearPeriod (circle q) L D)
    (s : q^2=3*γ)
include a s

omit a s in
theorem zero_average {v : ℝ → ℂ} {ν : ℂ} (j : ν≠0)
    (d : ∀ t, HasDerivAt v (ν*v t) t) (i : v L=v 0) :
    (∫ t in (0:ℝ)..L, v t)=0 := by
  have c := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((c.const_mul ν).intervalIntegrable 0 L)
  rw [i,sub_self,intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left j

theorem reverse_d (t : ℝ) : HasDerivAt (fun t => rotation q t*backward q (D t))
    (-2*(rate q:ℂ)*Complex.I*(rotation q t*backward q (D t))) t := by
  apply ((rotate_d q t).mul (backward_d a s t)).congr_deriv
  ring

theorem radial_d (t : ℝ) : HasDerivAt (fun t => rotation q t*(size q (D t):ℂ))
    (-(rate q:ℂ)*Complex.I*(rotation q t*(size q (D t):ℂ))) t := by
  apply ((rotate_d q t).mul (size_d a s t).ofReal_comp).congr_deriv
  push_cast;ring

theorem reverse_mean : (∫ t in (0:ℝ)..L, rotation q t*backward q (D t))=0 := by
  have i := Complex.ofReal_ne_zero.mpr (moving s)
  apply zero_average (mul_ne_zero (mul_ne_zero (by norm_num) i) Complex.I_ne_zero) (reverse_d a s)
  rw [closes a s,rotate_zero,show D L=D 0 by simpa only [zero_add] using a.periodic 0]

theorem radial_mean : (∫ t in (0:ℝ)..L, rotation q t*(size q (D t):ℂ))=0 := by
  have i := Complex.ofReal_ne_zero.mpr (moving s)
  apply zero_average (mul_ne_zero (neg_ne_zero.mpr i) Complex.I_ne_zero) (radial_d a s)
  rw [closes a s,rotate_zero,show D L=D 0 by simpa only [zero_add] using a.periodic 0]

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.zero_average
#print axioms ClosedSimilarity.Limits.Selected.Response.reverse_mean
#print axioms ClosedSimilarity.Limits.Selected.Response.radial_mean

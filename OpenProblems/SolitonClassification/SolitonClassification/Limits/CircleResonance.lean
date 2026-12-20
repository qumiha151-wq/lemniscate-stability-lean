import SolitonClassification.Limits.CircleModes

/-! # In the rotating frame exactly one nonzero mode is constant -/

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
theorem rotate_d (q t : ℝ) : HasDerivAt (rotation q)
    ((-(rate q):ℂ)*Complex.I*rotation q t) t := by
  apply ((((hasDerivAt_const_mul (-rate q)).ofReal_comp).mul_const Complex.I).cexp).congr_deriv
  rw [rotation,spin,Complex.ofReal_neg]
  ring

omit a s in
theorem rotate_zero (q : ℝ) : rotation q 0=1 := by rw [rotation,mul_zero,spin_zero]

theorem invariant (t : ℝ) : rotation q t*forward q (D t)=forward q (D 0) := by
  have d (y : ℝ) : HasDerivAt (fun y => rotation q y*forward q (D y)) 0 y := by
    apply ((rotate_d q y).mul (forward_d a s y)).congr_deriv
    ring
  have u := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) t 0
  rwa [rotate_zero,one_mul] at u

theorem active : forward q (D 0)≠0 := by
  obtain ⟨t,j⟩ := a.active s
  rw [←invariant a s t]
  apply mul_ne_zero (norm_ne_zero_iff.mp (by rw [rotation,spin_unit];norm_num))
  intro k
  apply j
  simpa [forward] using congrArg Complex.re k

theorem closes : rotation q L=1 := by
  have i := invariant a s L
  rw [show D L=D 0 by simpa only [zero_add] using a.periodic 0] at i
  exact mul_right_cancel₀ (active a s) (i.trans (one_mul _).symm)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.rotate_d
#print axioms ClosedSimilarity.Limits.Selected.Response.invariant
#print axioms ClosedSimilarity.Limits.Selected.Response.active
#print axioms ClosedSimilarity.Limits.Selected.Response.closes

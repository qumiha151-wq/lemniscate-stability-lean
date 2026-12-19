import SolitonClassification.Limits.FixedGap

/-! # Removing the two changes of scale leaves no zero mode -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem circular_kernel {q : ℝ} (h : q^2=3*γ) {d : State} (j : fderiv ℝ mean (circle q) d=0)
    (i : A d=0) (k : W d=0) : d=0 := by
  have g : γ≠0 := γ_pos.ne'
  have p : q≠0 := by rintro rfl;norm_num at h;exact g (by linarith)
  rw [circle_matrix h,jacobian,i,k] at j
  have x : X d=0 := by
    have a : -2*X d/3=0 := congrArg W j
    linarith
  have y : Y d=0 := by
    have b : γ*0+γ*0-2*q*Y d/3=0 := congrArg X j
    exact (mul_eq_zero.mp (show q*Y d=0 by linarith)).resolve_left p
  have b : B d=0 := by
    have a : γ*B d+q*X d/3=0 := congrArg Y j
    rw [x] at a
    exact (mul_eq_zero.mp (show γ*B d=0 by linarith)).resolve_left g
  exact Prod.ext x (Prod.ext y (Prod.ext k (Prod.ext i b)))

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.circular_kernel

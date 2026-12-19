import SolitonClassification.Limits.FullTrace

/-! # The radial direction and speed are constant on a regular zero-stress interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace FullTrace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : FullTrace Y W)
include a

theorem radial_direction (h : ∀ᶠ y in 𝓝 s, W y=0) (i : 0<‖Y s‖) :
    HasDerivAt (axis Y) 0 s := by
  obtain ⟨d,_,e⟩ := a.radial h i
  rcases e with e|e
  · apply direction_flat (r:=‖Y s‖⁻¹) i
    apply d.congr_deriv
    rw [e,axis,Complex.ofReal_inv,div_eq_inv_mul]
  · apply direction_flat (r:= -‖Y s‖⁻¹) i
    apply d.congr_deriv
    rw [e,axis,Complex.ofReal_neg,Complex.ofReal_inv,div_eq_inv_mul,neg_mul]

theorem constant_tangent {S : Set ℝ} (c : Convex ℝ S) (o : IsOpen S)
    (z : ∀ y ∈ S, W y=0) (j : ∀ y ∈ S, 0<‖Y y‖) (m : s∈S) (n : t∈S) :
    deriv Y t=deriv Y s := by
  have u (x) (hx : x∈S) : ∀ᶠ y in 𝓝 x, W y=0 := (o.eventually_mem hx).mono z
  have q (x) (hx : x∈S) : axis Y x=axis Y s :=
    zero_derivative c m hx fun y i => a.radial_direction (u y i) (j y i)
  have r (x) (hx : x∈S) : deriv Y x=deriv Y s ∨ deriv Y x= -deriv Y s := by
    have b := (a.radial (u x hx) (j x hx)).2.2
    rw [q x hx] at b
    rcases (a.radial (u s m) (j s m)).2.2 with v|v
    · rwa [v]
    rw [v,neg_neg,or_comm]
    exact b
  rcases r t n with e|e
  · exact e
  let f y := dist (deriv Y s) (deriv Y y)
  have v : ContinuousOn f S := fun y hy =>
    ContinuousAt.continuousWithinAt (show ContinuousAt f y from
      continuousAt_const.dist (a.smooth (u y hy) (j y hy)))
  have g := (a.radial (u s m) (j s m)).2.1
  obtain ⟨x,hx,h⟩ := c.isPreconnected.intermediate_value m n v
    (show (1:ℝ) ∈ Icc (f s) (f t) by simp [f,e,opposite_dist,g])
  rcases r x hx with b|b <;> simp [f,b,opposite_dist,g] at h

end FullTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.FullTrace.radial_direction
#print axioms ClosedSimilarity.Limits.FullTrace.constant_tangent

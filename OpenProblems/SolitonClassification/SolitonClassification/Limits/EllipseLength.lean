import SolitonClassification.Limits.LengthScale

/-! # An ellipse requires at least two full diameter lengths at speed gamma -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem opposite_dist (z : ℂ) : dist z (-z)=2*‖z‖ := by
  rw [dist_eq_norm_sub,sub_neg_eq_add,←two_mul,norm_mul,Complex.norm_ofNat]

theorem Ellipse.extremities {Y W : ℝ → ℂ} (h : Ellipse Y W) :
    ∃ s t, Y s=companion W 0 ∧ Y t= -companion W 0 := by
  obtain ⟨_,_,_,_,_,onto,f⟩ := h
  obtain ⟨s,h⟩ := onto (π/2)
  obtain ⟨t,j⟩ := onto (-(π/2))
  exact ⟨s,t,by simp [(f s).2.1,h],by simp [(f t).2.1,j]⟩

namespace ClosedTrace
variable {Y W : ℝ → ℂ} {L s t : ℝ} (a : ClosedTrace Y W L)
include a


theorem arc_bound {k : ℝ} (s t : ℝ)
    (bound : ∀ r u, r≤u → dist (Y r) (Y u) ≤ k*(u-r)) :
    2*dist (Y s) (Y t) ≤ k*L := by
  obtain ⟨u,hu,h⟩ := a.yp.exists_mem_Ico a.positive t s
  have i := bound s u hu.1
  have j := bound u (s+L) hu.2.le
  rw [a.yp s,dist_comm] at j
  rw [h]
  linarith

theorem ellipse_lower (h : Ellipse Y W) : 4*halfTime≤L := by
  have k (t : ℝ) : 0<‖W t‖ := (h.2.2.2.2.2.2 t).1
  have b (r u : ℝ) (v : r≤u) : dist (Y r) (Y u)≤γ*(u-r) := by
    rw [dist_comm,dist_eq_norm_sub]
    have e := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=deriv Y) (fun x _ => (a.velocity (k x)).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun x _ => (a.speed (k x)).le) (mem_univ r) (mem_univ u)
    rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr v)] at e
  obtain ⟨s,t,i,j⟩ := h.extremities
  have w := a.arc_bound s t b
  rw [i,j,opposite_dist,a.major] at w
  apply le_of_mul_le_mul_left _ γ_pos
  linarith [show γ*halfTime=3*omega0 from cross_duration]
end ClosedTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ClosedTrace.ellipse_lower

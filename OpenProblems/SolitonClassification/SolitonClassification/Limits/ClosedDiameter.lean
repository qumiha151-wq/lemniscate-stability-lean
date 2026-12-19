import SolitonClassification.Limits.EllipseLength

/-! # The complementary path between the two ends of a diameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Straight.central {Y W : ℝ → ℂ} (h : Straight Y W)
    {t : ℝ} (i : t∈Icc (-halfTime) halfTime) :
    Y t=(↑(γ*t):ℂ)*W 0 := (h.2.2.2 t i).1

theorem Straight.ends {Y W : ℝ → ℂ} (h : Straight Y W) :
    Y halfTime=(D:ℂ)*W 0 ∧ Y (-halfTime)= -((D:ℂ)*W 0) := by
  have i := half_pos
  rw [h.central (right_mem_Icc.mpr (by linarith : -halfTime≤halfTime)),
    h.central (left_mem_Icc.mpr (by linarith : -halfTime≤halfTime)),mul_neg,
    cross_duration,Complex.ofReal_neg,neg_mul]
  exact ⟨rfl,rfl⟩

namespace ClosedTrace
variable {Y W : ℝ → ℂ} {L s t : ℝ} (a : ClosedTrace Y W L)
include a


theorem room (h : Straight Y W) : 2*halfTime<L := by
  by_contra! d
  have i := a.positive
  have k : L/2∈Icc (-halfTime) halfTime := ⟨by linarith,by linarith⟩
  have g : -(L/2)∈Icc (-halfTime) halfTime := ⟨by linarith,by linarith⟩
  have w := a.yp (-(L/2))
  rw [show -(L/2)+L=L/2 by ring,h.central k,h.central g] at w
  have v := mul_right_cancel₀ (norm_pos_iff.mp a.peak_pos) w
  have j := Complex.ofReal_injective v
  nlinarith [γ_pos]

theorem ends_distance (h : Straight Y W) : dist (Y halfTime) (Y (-halfTime+L))=2*D := by
  rw [a.yp,h.ends.1,h.ends.2,opposite_dist,norm_mul,a.peak,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos]

theorem straight_lower (h : Straight Y W) : minLength ≤ L := by
  have v := a.chord halfTime (-halfTime+L)
  rw [a.ends_distance h,Real.dist_eq,abs_of_nonpos (by linarith [a.room h] :
    halfTime-(-halfTime+L)≤0)] at v
  unfold minLength
  linarith

theorem length : minLength≤L := by
  rcases a.classify with h|h
  · exact length_gap.le.trans (a.ellipse_lower h)
  exact a.straight_lower h
end ClosedTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ClosedTrace.straight_lower
#print axioms ClosedSimilarity.Limits.ClosedTrace.length

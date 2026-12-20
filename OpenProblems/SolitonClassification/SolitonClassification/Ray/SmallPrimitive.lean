import SolitonClassification.Ray.ShortProbe

/-! # A small primitive forces a small integrand on a shorter interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem probe {a b ε : ℝ} (gap : a < b) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ f g : ℝ → ℝ, SlopeCap f b →
      (∀ t ∈ Icc 0 b, HasDerivAt g (f t) t) →
      (∀ t ∈ Icc 0 b, |g t| ≤ η) → ∀ s ∈ Icc 0 a, |f s| ≤ ε := by
  obtain ⟨η,p,w⟩ := upper_probe gap e
  refine ⟨η,p,?_⟩
  intro f g cap d small t i
  have v := w (-f) (-g) (by
    intro s j
    obtain ⟨l,u,r⟩ := cap s j
    exact ⟨_,u.neg,by rwa [abs_neg]⟩)
    (fun s j => ⟨_,(d s j).neg,le_rfl⟩) (fun s j => by simpa using small s j) t i
  exact abs_le.mpr ⟨neg_le.mp v,w f g cap (fun s j => ⟨_,d s j,le_rfl⟩) small t i⟩

theorem square_capture {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p g : ℝ → ℝ, SlopeCap (fun t => p t ^ 2) 1 →
      Above g (fun t => p t ^ 2) 1 → g 1 - g 0 ≤ η →
      ∀ s ∈ Icc 0 (3/4 : ℝ), |p s| ≤ ε := by
  obtain ⟨η,h,w⟩ := upper_probe (by norm_num : (3:ℝ)/4 < 1) (sq_pos_of_pos e)
  refine ⟨η,h,?_⟩
  intro p g cap d small s i
  have mon {a b : ℝ} (v : 0 ≤ a) (u : b ≤ 1) (o : a ≤ b) : g a ≤ g b := by
    apply rises o
    intro t j
    obtain ⟨l,k,y⟩ := d t ⟨v.trans j.1,j.2.trans u⟩
    exact ⟨l,k,(sq_nonneg _).trans y⟩
  have f := w _ (fun t => g t - g 0) cap (by
    intro t j
    obtain ⟨l,k,y⟩ := d t j
    exact ⟨l,k.sub_const _,y⟩) (by
      intro t j
      rw [abs_of_nonneg (sub_nonneg.mpr (mon le_rfl j.2 j.1))]
      exact (sub_le_sub (mon j.1 le_rfl j.2) le_rfl).trans small) s i
  exact (sq_le_sq.mp f).trans (le_of_eq (abs_of_pos e))

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.probe
#print axioms ClosedSimilarity.Limits.Ray.square_capture

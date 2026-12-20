import SolitonClassification.Counting.GeometricAngles

/-! # Uniform parity law for small crossing angles of high-stress primitive profiles. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

theorem angle_theorem {N : ℕ} {δ : ℝ} (i : 0<N) (j : 0<δ) :
    ∃ K, 1<K ∧ ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → First p →
      |p.rotation|=N*(2*π) → ∃ M, AngleCount N M p K := by
  obtain ⟨A,a⟩ := primitive_periods j i
  obtain ⟨B,b⟩ := high_chart j
  obtain ⟨K,k,d⟩ := band_threshold i j
  have f : Tendsto twoThirds atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)
  obtain ⟨L,u⟩ := eventually_atTop.1 (f.eventually_gt_atTop (K^2))
  refine ⟨K,k,max (max A B) (max K L),?_⟩
  intro p h z r v
  obtain ⟨w,x⟩ := max_le_iff.mp h
  obtain ⟨M,m⟩ := a p (le_of_max_le_left w) z r v
  obtain ⟨g⟩ := b p (le_of_max_le_right w) z
  obtain ⟨_,e,q⟩ := d p (le_of_max_le_left x) z M m g
  exact ⟨M,q.physical e i m (one_pos.trans k) (u _ (le_of_max_le_right x))⟩

theorem AngleCount.narrow_iff {p : Profile} {N M : ℕ} {K : ℝ}
    (h : AngleCount N M p K) : (narrow p K).Nonempty ↔ Even N := by
  have f := h.finite.subset (narrow_sub p K)
  rw [←Set.ncard_pos f,h.small]
  split
  · exact iff_of_true h.positive (by assumption)
  · exact iff_of_false (by decide) (by assumption)

theorem AngleCount.odd_lower {p : Profile} {N M : ℕ} {K : ℝ}
    (h : AngleCount N M p K) (b : Odd N) {s t : ℝ}
    (i : s<t) (l : t<s+p.c.period) (m : p.X s=p.X t) : K⁻¹≤sineAt p s t := by
  by_contra! q
  have a := h.narrow_iff.mp ⟨_,(h.precise s t i l m).1.mpr q⟩
  exact Nat.not_even_iff_odd.mpr b a

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.angle_theorem
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.AngleCount.narrow_iff
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.AngleCount.odd_lower

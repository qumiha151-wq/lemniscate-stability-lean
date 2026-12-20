import SolitonClassification.Ray.FullReturn

/-! # A compactness criterion uniform in all shooting parameters and the endpoint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} {z : ℕ → Run L q c} {Y W : ℝ → ℂ}

theorem uniform_on {K : Set ℝ} (k : IsCompact K) (P : Run L q c → ℝ → Prop)
    (test : ∀ z : ℕ → Run L q c, Tendsto (fun n => (z n).R) atTop atTop →
      ∀ Y W, Departure (fun n => (z n).motion) Y W →
      ∀ a ∈ K, ∀ s : ℕ → ℝ, (∀ n, s n ∈ K) → Tendsto s atTop (𝓝 a) →
        ∀ᶠ n in atTop, P (z n) (s n)) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R → ∀ t ∈ K, P x t := by
  by_contra! y
  choose z r t d f using fun n : ℕ => y n
  have u := tendsto_atTop_mono r tendsto_natCast_atTop_atTop
  obtain ⟨a,i,φ,e,l⟩ := k.tendsto_subseq d
  have v := u.comp e.tendsto_atTop
  obtain ⟨ψ,j,Y,W,h⟩ := compact (z := z ∘ φ) v
  obtain ⟨n,g⟩ := (test ((z ∘ φ) ∘ ψ) (v.comp j.tendsto_atTop) Y W h a i
    ((t ∘ φ) ∘ ψ) (fun n => d _) (l.comp j.tendsto_atTop)).exists
  exact f _ g

theorem bearing_limit (r : Tendsto (fun n => (z n).R) atTop atTop)
    (h : Departure (fun n => (z n).motion) Y W) :
    Tendsto (fun n => unitDir (z n).β) atTop (𝓝 (Y 0)) := by
  simpa only [sub_sub_cancel,sub_zero] using (h.conv.point 0).sub (base_limit r).1

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.uniform_on
#print axioms ClosedSimilarity.Limits.Ray.Run.bearing_limit

import SolitonClassification.Ray.OutgoingLimit

/-! # A finite-interval derivative estimate for a one-sided differential inequality -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

/-- The functions need only satisfy the inequalities on the displayed segment.
A fixed derivative cap keeps the successive applications uniform. -/
def SlopeCap (f : ℝ → ℝ) (b : ℝ) :=
  ∀ t ∈ Icc 0 b, ∃ v, HasDerivAt f v t ∧ |v| ≤ 1000

def Above (g f : ℝ → ℝ) (b : ℝ) :=
  ∀ t ∈ Icc 0 b, ∃ v, HasDerivAt g v t ∧ f t ≤ v

theorem upper_probe {a b ε : ℝ} (gap : a < b) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ f g : ℝ → ℝ, SlopeCap f b → Above g f b →
      (∀ t ∈ Icc 0 b, |g t| ≤ η) → ∀ s ∈ Icc 0 a, f s ≤ ε := by
  let r := min (b-a) (ε/2000)
  have p : 0 < r := lt_min (sub_pos.mpr gap) (by positivity)
  have q : r ≤ b-a := min_le_left _ _
  have y : r ≤ ε/2000 := min_le_right _ _
  refine ⟨ε*r/8,by positivity,?_⟩
  intro f g slope above small s i
  have u : s ≤ s+r := le_add_of_nonneg_right p.le
  have v : s+r ≤ b := by linarith [i.2]
  have low (t) (j : t ∈ Icc s (s+r)) : f s - ε/2 ≤ f t := by
    have h := travel (f := f) (C := 1000) j.1 (fun x w =>
      slope x ⟨i.1.trans w.1,w.2.trans (j.2.trans v)⟩)
    linarith only [(abs_le.mp h).1,y,j.2]
  have d := rises (f := fun t => g t - (f s - ε/2)*t) u (by
    intro t j
    obtain ⟨w,h,l⟩ := above t ⟨i.1.trans j.1,j.2.trans v⟩
    exact ⟨_,h.sub ((hasDerivAt_id' t).const_mul (f s - ε/2)),
      by linarith only [low t j,l]⟩)
  apply le_of_mul_le_mul_right _ p
  linarith only [d,mul_pos e p,(abs_le.mp (small s ⟨i.1,u.trans v⟩)).1,
    (abs_le.mp (small (s+r) ⟨i.1.trans u,v⟩)).2]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.upper_probe

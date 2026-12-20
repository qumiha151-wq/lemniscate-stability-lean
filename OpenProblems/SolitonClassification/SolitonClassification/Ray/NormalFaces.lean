import SolitonClassification.Ray.CurvatureFaces

/-! # A fixed angular margin throughout both normal support faces -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Launch

/-- The tolerance depends only on the initial rectangle and the fixed initial length.
The remaining two inequalities concern only points after the initial segment. -/
theorem d_face {S a m : ℝ} (l : Launch S a m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : Shot), Near x S m → ∀ σ : ℝ, σ^2 = 1 →
      σ*x.F 0 = a/1000 → ∀ M : ℝ, S ≤ M →
      (∀ s ∈ Icc S M, |x.k s| ≤ 1/2) → x.k M*x.v M < δ → σ*x.θ M < -δ := by
  let b := a/1000
  let T := (b/4)/(S+1)
  have ps := zero_lt_one.trans_le l.base
  have pb : 0 < b := div_pos l.pos (by norm_num)
  have pt : 0 < T := by unfold T; positivity
  have b1 : b ≤ 1 := by unfold b; linarith [l.radius]
  have ts : T ≤ S := by
    unfold T
    exact le_trans ((div_le_iff₀ (by positivity)).mpr (by linarith) : T ≤ 1) l.base
  refine ⟨min (b^2*T^3/48) (b*T^3/96), by positivity, ?_⟩
  intro x u σ one f M sm h z
  refine lt_of_lt_of_le (x.support_face (b := b) one pb pt (ts.trans sm) f ?_ ?_
    (z.trans_le (min_le_left _ _))) (neg_le_neg (min_le_right _ _))
  · intro s g
    rcases le_total s S with r | r
    · exact (u.k s ⟨g.1,r⟩).trans l.small
    · exact h s ⟨r,g.2⟩
  · intro s g
    have p : s ∈ Icc 0 S := ⟨g.1,g.2.trans ts⟩
    constructor
    · apply (l.F_local u s p).trans
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp g.2
    · apply (pow_le_pow_left₀ (abs_nonneg _) (u.k s p) 3).trans
      unfold b
      linarith only [l.cubic]

end Launch

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Launch.d_face

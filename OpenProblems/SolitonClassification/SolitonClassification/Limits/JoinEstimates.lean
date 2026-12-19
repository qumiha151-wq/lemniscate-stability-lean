import SolitonClassification.Limits.FirstContact

/-! # Gluing high and low stress estimates with a length charge -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- High intervals have two endpoint errors. Each visit to low stress
absorbs them at a fixed cost B, charged to the ensuing interval of length δ.
Only the last (possibly shorter) visit contributes an uncharged remainder. -/
theorem ArcEstimate.join {P : ℝ → ℝ → ℝ → Prop} (p : ArcEstimate P)
    {w J : ℝ → ℝ} {A B R δ η : ℝ}
    (c : Continuous w) (k : 0<δ) (b : 0≤B) (r : 0≤R) (j : ∀ x, 0≤J x)
    (budget : 3*B≤R*δ)
    (start : ∀ s t, s≤t → t-s≤δ → w s≤η → w t≤2*η)
    (small : ∀ x, w x≤2*η → J x≤B)
    (high : ∀ s t, s<t → (∀ x∈Icc s t, η≤w x) → P s t (A*(t-s)+J s+J t))
    (low : ∀ s t, s≤t → t-s≤δ → (∀ x∈Icc s t, w x≤2*η) → P s t (A*(t-s)+B))
    (s t : ℝ) (l : s≤t) :
    P s t ((A+R)*(t-s)+J s+J t+2*B) := by
  have u (x y : ℝ) (i : x≤y) (m : x=y ∨ ∀ z∈Icc x y, η≤w z) :
      P x y (A*(y-x)+J x+J y) := by
    rcases i.eq_or_lt with d|d
    · subst y
      exact p.mono le_rfl (p.zero x) (by linarith [j x])
    exact high x y d (m.resolve_left d.ne)
  obtain ⟨n,h⟩ := exists_nat_gt ((t-s)/δ)
  have q : t-s≤n*δ := ((div_lt_iff₀ k).mp h).le
  clear h
  induction n generalizing s with
  | zero =>
    have e : s=t := by norm_num at q;linarith
    subst t
    exact p.mono le_rfl (p.zero s) (by linarith [j s])
  | succ n ih =>
    by_cases m : ∃ y∈Icc s t, w y≤η
    · obtain ⟨x,i,hx,v⟩ := first_low c m
      have a := u s x i.1 v
      have o := small x (start x x le_rfl (by linarith) hx)
      rcases le_total t (x+δ) with e|e
      · have g := low x t i.2 (by linarith)
          fun z hz => start x z hz.1 (by linarith [hz.2]) hx
        exact p.mono l (p.add i.1 i.2 a g)
          (by linarith [j t,mul_nonneg r (sub_nonneg.mpr l)])
      · have bw : w (x+δ)≤2*η := start x (x+δ) (by linarith) (by linarith) hx
        have g := low x (x+δ) (by linarith) (by linarith)
          fun z hz => start x z hz.1 (by linarith [hz.2]) hx
        have t0 := ih (s:=x+δ) e (by rw [Nat.cast_succ] at q;linarith [i.1])
        have tail := p.add (by linarith) e g t0
        exact p.mono l (p.add i.1 i.2 a tail)
          (by linarith [small _ bw,mul_nonneg r (sub_nonneg.mpr i.1)])
    push Not at m
    exact p.mono l (u s t l (.inr (fun x hx => (m x hx).le)))
      (by linarith [mul_nonneg r (sub_nonneg.mpr l)])

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ArcEstimate.join

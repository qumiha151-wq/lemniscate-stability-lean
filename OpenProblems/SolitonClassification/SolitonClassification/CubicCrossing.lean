import SolitonClassification.CrossingSplit

noncomputable section
open Set
namespace ClosedSimilarity.SlowStress

/-- Quantitative stability of a cubic crossing with nonzero offset.
The derivative may change sign in the central region. -/
theorem cubic_crossing (f v : ℝ → ℝ) {R δ η c : ℝ}
    (rp : 0 < R) (dp : 0 ≤ δ)
    (inner : δ^3/3 + η < |c|) (outer : |c| + η < R^3/3)
    (hd : ∀ x ∈ Icc (-R) R, HasDerivAt f (v x) x)
    (err : ∀ x ∈ Icc (-R) R, |f x - (x^3/3+c)| ≤ η)
    (de : ∀ x ∈ Icc (-R) R, x^2 - δ^2 ≤ v x) :
    ∃ x ∈ Ioo (-R) R, f x = 0 ∧ 0 < v x ∧
      ∀ y ∈ Icc (-R) R, f y = 0 → y=x := by
  have lr : -R < R := by linarith
  have neg : f (-R) < 0 := by
    have e := (abs_le.mp (err _ (left_mem_Icc.mpr lr.le))).2
    linarith only [e,outer,le_abs_self c]
  have pos : 0 < f R := by
    have e := (abs_le.mp (err _ (right_mem_Icc.mpr lr.le))).1
    linarith only [e,outer,neg_le_abs c]
  have cont : ContinuousOn f (Icc (-R) R) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,zx⟩ := intermediate_value_Icc lr.le cont
    (show (0:ℝ) ∈ Icc (f (-R)) (f R) from ⟨neg.le,pos.le⟩)
  have xx : x ∈ Ioo (-R) R := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
    · intro h
      rw [← h] at zx
      exact neg.ne zx
    · intro h
      rw [h] at zx
      exact pos.ne' zx
  have cm {s t : ℝ} (h : s ≤ t) : s^3 ≤ t^3 := by
    have a : 0 ≤ t^2+t*s+s^2 := by nlinarith [sq_nonneg (s+t)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) a]
  have away (s t : ℝ) (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R)
      (zs : f s = 0) (zt : f t = 0) (u : ℝ) (us : s ≤ u) (ut : u ≤ t) :
      0 < v u := by
    have h := de u ⟨hs.1.trans us,ut.trans ht.2⟩
    have side : u < -δ ∨ δ < u := by
      rcases lt_or_ge c 0 with hc|hc
      · right
        rw [abs_of_neg hc] at inner
        by_contra! hle
        linarith only [inner,(abs_le.mp (err s hs)).2,zs,cm (us.trans hle)]
      · left
        rw [abs_of_nonneg hc] at inner
        by_contra! hle
        linarith only [inner,(abs_le.mp (err t ht)).1,zt,cm (hle.trans ut)]
    rcases side with hl|hr
    · nlinarith only [h,hl,dp]
    · nlinarith only [h,hr,dp]
  have sep (s t : ℝ) (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R)
      (zs : f s = 0) (zt : f t = 0) (st : s < t) : False := by
    have sub := Icc_subset_Icc hs.1 ht.2
    obtain ⟨u,hu,zu⟩ := exists_hasDerivAt_eq_zero st (cont.mono sub)
      (zs.trans zt.symm) (fun u hu => hd u (sub (Ioo_subset_Icc_self hu)))
    exact (away s t hs ht zs zt u hu.1.le hu.2.le).ne' zu
  refine ⟨x,xx,zx,away x x hx hx zx zx x le_rfl le_rfl,?_⟩
  intro y hy zy
  exact le_antisymm (le_of_not_gt (sep x y hx hy zx zy)) (le_of_not_gt (sep y x hy hx zy zx))

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.cubic_crossing

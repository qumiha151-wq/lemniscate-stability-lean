import LengthGrowth.ActualFlow.ShortProfile

/-! Zero count for the physical curvature of the short shooting profile. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

theorem positive_tail {a : Profile}
    (tail : ∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ tube * Real.exp (-t/5))
    {s : ℝ} (hs : 48 ≤ s) : 0 < a.k s := by
  have b := tail (s-48) (sub_nonneg.mpr hs)
  rw [show 48+(s-48) = s by ring] at b
  have e : Real.exp (-(s-48)/5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs])
  have q : |a.k s-1| ≤ tube * Real.exp (-(s-48)/5) :=
    (coord4 (readout (profileState a s)) 0).trans b
  have t := q.trans (mul_le_of_le_one_right tube_pos.le e)
  unfold tube at t
  linarith only [(abs_le.mp t).1]

/-- Exactly three simple zeros. The five finite tests are imposed on the
actual profile, so no legacy mesh or sign assumptions at its nodes are needed. -/
theorem three_zeros (a : Profile)
    (odd : ∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s))
    (tail : ∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ tube * Real.exp (-t/5))
    (first : ∀ s ∈ Icc (0:ℝ) (1/4), a.p s < -1)
    (neg : ∀ s ∈ Icc (1/4:ℝ) (5/2), a.k s < 0)
    (cross : ∀ s ∈ Icc (5/2:ℝ) (11/4), 1/2 < a.p s)
    (mid : 0 < a.k (21/8))
    (pos : ∀ s ∈ Icc (11/4:ℝ) 48, 0 < a.k s) :
    ∃ r : ℝ, 5/2 < r ∧ r < 21/8 ∧ ∀ s,
      (a.k s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧ (a.k s = 0 → a.p s ≠ 0) := by
  have atZero := odd 0 le_rfl
  rw [neg_zero] at atZero
  have center : a.k 0 = 0 := by
    have e : a.k 0 = -a.k 0 := congrFun atZero 0
    linarith only [e]
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have down : StrictAntiOn a.k (Icc (0:ℝ) (1/4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) ck.continuousOn
    intro s hs
    rw [(a.dk s).deriv]
    exact (first s (interior_subset hs)).trans (by norm_num)
  have up : StrictMonoOn a.k (Icc (5/2:ℝ) (11/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) ck.continuousOn
    intro s hs
    rw [(a.dk s).deriv]
    exact lt_trans (by norm_num) (cross s (interior_subset hs))
  have l := neg (5/2) ⟨by norm_num,le_rfl⟩
  obtain ⟨r,hr,hk⟩ := intermediate_value_Ioo (f:=a.k)
    (by norm_num : (5:ℝ)/2 ≤ 21/8) ck.continuousOn
    (show (0:ℝ) ∈ Ioo (a.k (5/2)) (a.k (21/8)) from ⟨l,mid⟩)
  have pr : 0 < r := by linarith only [hr.1]
  have rc : r ∈ Icc (5/2:ℝ) (11/4) := ⟨hr.1.le,by linarith only [hr.2]⟩
  have simple : a.p r ≠ 0 := ne_of_gt (lt_trans (by norm_num) (cross r rc))
  have positive (s : ℝ) (hs : 0 < s) : a.k s = 0 ↔ s = r := by
    refine ⟨fun z => ?_,fun e => e.symm ▸ hk⟩
    by_cases f : s ≤ 1/4
    · have d := down (show (0:ℝ) ∈ Icc (0:ℝ) (1/4) from ⟨le_rfl,by norm_num⟩)
        ⟨hs.le,f⟩ hs
      exact False.elim (d.ne (z.trans center.symm))
    by_cases g : s ≤ 5/2
    · exact False.elim ((neg s ⟨(le_of_not_ge f),g⟩).ne z)
    by_cases h : s ≤ 11/4
    · exact up.injOn ⟨le_of_not_ge g,h⟩ rc (z.trans hk.symm)
    by_cases last : s ≤ 48
    · exact False.elim ((pos s ⟨le_of_not_ge h,last⟩).ne' z)
    exact False.elim ((positive_tail tail (le_of_not_ge last)).ne' z)
  refine ⟨r,hr.1,hr.2,fun s => ?_⟩
  rcases lt_trichotomy s 0 with hs|hs|hs
  · have pair := odd (-s) (neg_nonneg.mpr hs.le)
    rw [neg_neg] at pair
    have k : a.k s = -a.k (-s) := congrFun pair 0
    have d : a.p s = a.p (-s) := congrFun pair 1
    have q : a.k s = 0 ↔ s = -r := by
      rw [k,neg_eq_zero,positive (-s) (neg_pos.mpr hs),neg_eq_iff_eq_neg]
    refine ⟨q.trans (by simp [hs.ne,ne_of_lt (hs.trans pr)]),fun z => ?_⟩
    rw [d,q.mp z,neg_neg]
    exact simple
  · subst s
    have pn : a.p 0 ≠ 0 := ne_of_lt ((first 0 ⟨le_rfl,by norm_num⟩).trans (by norm_num))
    simp [center,pn]
  · refine ⟨(positive s hs).trans (by simp [hs.ne',show s ≠ -r by linarith]),fun z => ?_⟩
    rw [(positive s hs).mp z]
    exact simple

#print axioms positive_tail
#print axioms three_zeros

end LengthGrowth.RotatingFront.Short

import LengthGrowth.Inflections.HalfRoots

/-! # Reversing the return arc leaves both sets of three roots strictly inside their halves -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

variable {A B : ℝ} {f g q : ℝ → ℝ}

def folded (f : ℝ → ℝ) (x : ℝ) :=
  let y := toIcoMod (by norm_num : 0 < (4:ℝ)) 0 x
  if y ≤ 2 then f y else f (4-y)

theorem folded_period (f : ℝ → ℝ) : Function.Periodic (folded f) 4 := by
  intro x
  simp only [folded,toIcoMod_add_right]

theorem folded_left {x : ℝ} (i : x ∈ Icc (0:ℝ) 2) : folded f x = f x := by
  have a : x ∈ Ico (0:ℝ) (0+4) := ⟨i.1,by linarith [i.2]⟩
  simp [folded,(toIcoMod_eq_self (by norm_num : (0:ℝ) < 4)).mpr a,i.2]

theorem folded_right {x : ℝ} (i : x ∈ Ico (2:ℝ) 4) : folded f x = f (4-x) := by
  have a : x ∈ Ico (0:ℝ) (0+4) := ⟨by linarith [i.1],by linarith [i.2]⟩
  rcases i.1.eq_or_lt with r|r
  · subst x
    rw [folded_left (by norm_num : (2:ℝ) ∈ Icc 0 2)]
    norm_num
  simp [folded,(toIcoMod_eq_self (by norm_num : (0:ℝ) < 4)).mpr a,not_le.mpr r]

theorem ArcRoots.count_pair (h : ArcRoots f 0 2) :
    (zeros (folded f) 0 2).ncard = 3 ∧ (zeros (folded f) 2 2).ncard = 3 := by
  let S := {x ∈ Icc (0:ℝ) 2 | f x = 0}
  have a : zeros (folded f) 0 2 = S := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,e⟩
      have v : x ∈ Icc (0:ℝ) 2 := ⟨i,by linarith⟩
      exact ⟨v,(folded_left v).symm.trans e⟩
    rintro ⟨i,e⟩
    exact ⟨⟨i.1,by linarith [(h.regular x i e).1.2]⟩,(folded_left i).trans e⟩
  have b : BijOn (fun x => 4-x) (zeros (folded f) 2 2) S := by
    refine ⟨?_,fun _ _ _ _ e => sub_right_injective e,?_⟩
    · rintro x ⟨⟨i,j⟩,e⟩
      have r : x ∈ Ico (2:ℝ) 4 := ⟨i,by linarith⟩
      exact ⟨⟨by linarith,by linarith⟩,(folded_right r).symm.trans e⟩
    rintro x ⟨i,e⟩
    obtain ⟨p,q⟩ := (h.regular _ i e).1
    have j : 4-x ∈ Ico (2:ℝ) 4 := ⟨by linarith,by linarith⟩
    exact ⟨4-x,⟨⟨j.1,by linarith⟩,(folded_right j).trans (by rw [sub_sub_cancel,e])⟩,
      sub_sub_cancel _ _⟩
  rw [a]
  exact ⟨h.count,b.ncard_eq.trans h.count⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.folded_period
#print axioms LengthGrowth.Inflections.ArcRoots.count_pair

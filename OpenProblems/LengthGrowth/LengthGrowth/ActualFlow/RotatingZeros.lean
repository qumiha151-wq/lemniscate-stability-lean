import LengthGrowth.ActualFlow.RotatingCertificate
import LengthGrowth.ActualFlow.NodeSigns

noncomputable section
namespace LengthGrowth.RotatingFront.Matching

variable {T : FrontTable} {a : Profile}

theorem transfer {x y l : ℝ} (b : |y| ≤ l) (d : |x-y| ≤ 3/10^12) :
    |x| ≤ l + 1/1000 := by
  have h := abs_add_le (x-y) y
  rw [sub_add_cancel] at h
  linarith

theorem Traces.nodeSigns (h : Traces T a) (c : SignTests T) : NodeSigns a := by
  have gap (i : Fin 896) (t : ℝ) (ht : t ∈ I) (j : Fin 5) :
      |profileState a ((i.val+t)/8) j - (T.slab i).q t j| ≤ 3/10^12 :=
    (coord _ j).trans (h.near i t ht)
  refine ⟨?_,h.origin.1,?_,?_,fun _ hs => h.front.tail_positive hs⟩
  · intro i t ht
    obtain ⟨k,f,_⟩ := (T.slab i).box t ht
    refine ⟨?_,?_,?_⟩
    · exact (transfer k (gap i t ht 0)).trans (by norm_num)
    · exact (transfer (c.pbound i t ht) (gap i t ht 1)).trans (by norm_num)
    · exact (transfer f (gap i t ht 2)).trans (by norm_num)
  · intro i
    have z := gap i 0 ⟨le_rfl,zero_le_one⟩
    rw [T.first, add_zero] at z
    rcases c.separated i with hk|hp
    · left
      have e : |a.k (i.val/8) - T.p i.castSucc 0| ≤ 3/10^12 := z 0
      linarith only [hk,e,abs_sub_abs_le_abs_sub (T.p i.castSucc 0) (a.k (i.val/8)),
        abs_sub_comm (a.k (i.val/8)) (T.p i.castSucc 0)]
    · right
      have e : |a.p (i.val/8) - T.p i.castSucc 1| ≤ 3/10^12 := z 1
      linarith only [hp,e,abs_sub_abs_le_abs_sub (T.p i.castSucc 1) (a.p (i.val/8)),
        abs_sub_comm (a.p (i.val/8)) (T.p i.castSucc 1)]
  · intro i
    have z := gap i 1 ⟨zero_le_one,le_rfl⟩ 0
    rw [T.last] at z
    have e : |a.k ((i.val+1)/8) - T.p i.succ 0| ≤ 3/10^12 := z
    have v := c.side i
    have q := abs_le.mp e
    split <;> rename_i hi
    · rw [if_pos hi] at v
      linarith
    · rw [if_neg hi] at v
      linarith

/-- The solution on the whole line has precisely three simple zeros,
with the positive one in the specified open mesh interval. -/
theorem three_zeros (T : FrontTable) (c : SignTests T) :
    ∃ (a : Profile) (r : ℝ), Front a ∧ Traces T a ∧ 20/8 < r ∧ r < 21/8 ∧
      ∀ s, (a.k s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧ (a.k s = 0 → a.p s ≠ 0) := by
  obtain ⟨a,b,h⟩ := profile_of_table T
  obtain ⟨r,hr,hr',p,eq⟩ := (h.nodeSigns c).unique
  refine ⟨a,r,b,h,hr,hr',?_⟩
  intro s
  have pos : 0 < r := by linarith
  rcases lt_trichotomy s 0 with hs|hs|hs
  · have q := eq (-s) (by linarith)
    obtain ⟨k,d,_⟩ := b.parity s
    rw [k,neg_eq_zero,neg_eq_iff_eq_neg] at q
    refine ⟨q.trans (by simp [hs.ne,ne_of_lt (hs.trans pos)]),fun hk => ?_⟩
    rw [q.mp hk,(b.parity r).2.1]
    exact p
  · subst s
    simp only [b.origin.1,or_true,true_or,true_implies,true_and]
    linarith [b.slope.2]
  · refine ⟨(eq s hs).trans (by simp [hs.ne',show s ≠ -r by linarith]),fun hk => ?_⟩
    rw [(eq s hs).mp hk]
    exact p

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.three_zeros

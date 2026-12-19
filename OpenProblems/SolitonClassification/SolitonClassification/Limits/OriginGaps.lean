import SolitonClassification.Limits.RadiusJump

/-! # Countably many gaps in the closed set of all visits to the origin -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- Endpoints of maximal open intervals missing the origin. Both ordinary
centers and accumulation points of centers are allowed as endpoints. -/
def gaps (Y : ℝ → ℂ) (s t : ℝ) : Set (ℝ × ℝ) :=
  {p | s≤p.1 ∧ p.2≤t ∧ p.1<p.2 ∧ Y p.1=0 ∧ Y p.2=0 ∧ ∀ x∈Ioo p.1 p.2, Y x≠0}

theorem gaps_disjoint (Y : ℝ → ℂ) (s t : ℝ) :
    (gaps Y s t).PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
  intro p i q j n
  apply disjoint_left.mpr
  intro x a b
  apply n
  apply Prod.ext
  · exact le_antisymm (le_of_not_gt fun l =>
      j.2.2.2.2.2 p.1 ⟨l,a.1.trans b.2⟩ i.2.2.2.1)
      (le_of_not_gt fun l => i.2.2.2.2.2 q.1 ⟨l,b.1.trans a.2⟩ j.2.2.2.1)
  exact le_antisymm (le_of_not_gt fun l =>
    i.2.2.2.2.2 q.2 ⟨a.1.trans b.2,l⟩ j.2.2.2.2.1)
    (le_of_not_gt fun l => j.2.2.2.2.2 p.2 ⟨b.1.trans a.2,l⟩ i.2.2.2.2.1)

theorem gaps_countable (Y : ℝ → ℂ) (s t : ℝ) : (gaps Y s t).Countable :=
  (gaps_disjoint Y s t).countable_of_nonempty_interior fun p i => by
    rw [isOpen_Ioo.interior_eq];exact nonempty_Ioo.mpr i.2.2.1

theorem gap_exists {Y : ℝ → ℂ} {s t x : ℝ} (a : Continuous Y) (p : Y s=0)
    (q : Y t=0) (i : x∈Icc s t) (h : Y x≠0) :
    ∃ g : gaps Y s t, x∈Ioo g.val.1 g.val.2 := by
  have z := isClosed_eq a (continuous_const (y:=(0:ℂ)))
  obtain ⟨u,⟨b,c⟩,d⟩ := ((isCompact_Icc (a:=s) (b:=x)).inter_right z).exists_isGreatest
    ⟨s,left_mem_Icc.mpr i.1,p⟩
  obtain ⟨v,⟨r,m⟩,w⟩ := ((isCompact_Icc (a:=x) (b:=t)).inter_right z).exists_isLeast
    ⟨t,right_mem_Icc.mpr i.2,q⟩
  have j := b.2.lt_of_ne (fun e => h (e ▸ (show Y u=0 from c)))
  have k := r.1.lt_of_ne (fun e => h (e.symm ▸ (show Y v=0 from m)))
  refine ⟨⟨(u,v),b.1,r.2,j.trans k,c,m,?_⟩,j,k⟩
  intro y l e
  rcases le_total y x with f|f
  · exact l.1.not_ge (d ⟨⟨b.1.trans l.1.le,f⟩,e⟩)
  exact l.2.not_ge (w ⟨⟨f,l.2.le.trans r.2⟩,e⟩)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.gaps_countable
#print axioms ClosedSimilarity.Limits.gap_exists

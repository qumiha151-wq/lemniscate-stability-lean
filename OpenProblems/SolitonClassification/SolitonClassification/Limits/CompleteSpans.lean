import SolitonClassification.Limits.TimeBudget

/-! # Two zero-stress cuts select complete traversals without endpoint ambiguity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def marks (Y W : ℝ → ℂ) (s t : ℝ) := Ioc s t ∩ centers Y W

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem marks_countable (s t : ℝ) : (marks Y W s t).Countable :=
  Set.Countable.mono inter_subset_right a.centers_countable

theorem cut_left (p : W s=0) (h : c∈centers Y W) :
    s≤leftEnd W c ∨ rightEnd W c≤s := by
  by_contra! i
  have u : s∈spanAt W c := by rw [(a.passage h).1];exact i
  exact (norm_pos_iff.mp (active u)) p

theorem whole (p : W s=0) (q : W t=0) (h : c∈marks Y W s t) :
    s≤leftEnd W c ∧ rightEnd W c≤t := by
  have i := inside h.2
  exact ⟨(a.cut_left p h.2).resolve_right (h.1.1.trans i.2).not_ge,
    (a.cut_left q h.2).resolve_left (i.1.trans_le h.1.2).not_ge⟩

theorem crossing_union (p : W s=0) (q : W t=0) :
    Ioc s t ∩ crossingTimes W = ⋃ c : marks Y W s t, spanAt W c := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨l,r⟩,w⟩
    obtain ⟨c,h,m⟩ := a.contains (norm_pos_iff.mpr w)
    have i := ((a.passage h).1 ▸ m : x∈Ioo (leftEnd W c) (rightEnd W c))
    have j := inside h
    have u := (a.cut_left p h).resolve_right (l.trans i.2).not_ge
    have v := (a.cut_left q h).resolve_left (i.1.trans_le r).not_ge
    exact ⟨⟨c,⟨u.trans_lt j.1,j.2.le.trans v⟩,h⟩,m⟩
  rintro ⟨c,i⟩
  have b := a.whole p q c.2
  refine ⟨?_,norm_pos_iff.mp (active i)⟩
  rw [(a.passage c.2.2).1] at i
  exact ⟨b.1.trans_lt i.1,i.2.le.trans b.2⟩

theorem spans_disjoint (s t : ℝ) : Pairwise (fun c d : marks Y W s t =>
    Disjoint (spanAt W c) (spanAt W d)) := by
  intro c d j
  apply disjoint_left.mpr
  intro x i u
  have e : spanAt W c=spanAt W d := (connectedComponentIn_eq i).trans
    (connectedComponentIn_eq u).symm
  exact j (Subtype.ext (a.unique d.2.2 c.2.2 (e ▸ start c.2.2.2)))

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.whole
#print axioms ClosedSimilarity.Limits.Chain.crossing_union
#print axioms ClosedSimilarity.Limits.Chain.spans_disjoint

import SolitonClassification.Limits.DisjointPassages

/-! # Exact alternation and the length of the gap between consecutive diameters -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem quiet (h : c∈centers Y W) (k : d∈centers Y W)
    (next : ∀ x∈Ioo c d, x∉centers Y W) (i : s∈Ioo (rightEnd W c) (leftEnd W d)) :
    W s=0 := by
  by_contra u
  obtain ⟨x,g,e⟩ := a.contains (norm_pos_iff.mpr u)
  rw [(a.passage g).1] at e
  refine next x ⟨?_,?_⟩ g
  · by_contra! l
    rcases l.eq_or_lt with rfl|l
    · exact e.2.not_ge i.1.le
    exact (e.2.trans_le (a.ordered g h l)).not_ge ((inside h).1.trans
      ((inside h).2.trans i.1)).le
  · by_contra! l
    rcases l.eq_or_lt with rfl|l
    · exact e.1.not_ge i.2.le
    exact ((a.ordered k g l).trans_lt e.1).not_ge (i.2.trans
      ((inside k).1.trans (inside k).2)).le

/-- The complement of simultaneous zeros is the natural domain for
the alternation law. Endpoints are allowed to coincide. -/
theorem alternate (h : c∈centers Y W) (k : d∈centers Y W) (l : c<d)
    (next : ∀ x∈Ioo c d, x∉centers Y W)
    (live : ∀ x∈Ioo c d, W x=0 → Y x≠0) :
    axis W d= -axis W c ∧
    leftEnd W d-rightEnd W c=|amplitude W d-amplitude W c| ∧
    d-c=halfSpan W c+halfSpan W d+|amplitude W d-amplitude W c| := by
  have m := a.ordered h k l
  have z (x : ℝ) (e : x∈Ioo (rightEnd W c) (leftEnd W d)) := a.quiet h k next e
  obtain ⟨r,v,_,f⟩ := a.radial_bridge m z (fun x e =>
    norm_pos_iff.mpr (live x ⟨(inside h).2.trans e.1,e.2.trans (inside k).1⟩ (z x e)))
  have p := f _ (left_mem_Icc.mpr m)
  have q := f _ (right_mem_Icc.mpr m)
  rw [(a.end_size h).2,(a.endpoints h).2.1] at p
  rw [(a.end_size k).1,(a.endpoints k).1] at q
  rw [(a.end_size k).1,(a.end_size h).2] at r
  have pc := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (amp h).ne') p
  have pd := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (amp k).ne')
    (show (amplitude W d:ℂ)*axis W d=(amplitude W d:ℂ)*(-v) by rw [mul_neg,←q,neg_neg])
  refine ⟨by rw [pc,pd],r.symm,?_⟩
  rw [r,leftEnd,rightEnd]
  ring

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.quiet
#print axioms ClosedSimilarity.Limits.Chain.alternate

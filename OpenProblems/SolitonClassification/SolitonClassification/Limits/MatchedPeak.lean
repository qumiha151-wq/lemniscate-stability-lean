import SolitonClassification.Limits.CoverBoth

/-! # A matching curvature gives the same actual maximum stress, independently of coverings -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem peak_eq_of_shift {p p' : Profile} {x y : ℝ}
    (h : ∀ t, p.c.k (t+x)=p'.c.k (t+y)) : p.H=p'.H := by
  have s (t : ℝ) : Radius.stress p.c (t+x)=Radius.stress p'.c (t+y) := by
    have d := (p.c.dk _).comp t ((hasDerivAt_id' t).add_const x)
    have b := (p'.c.dk _).comp t ((hasDerivAt_id' t).add_const y)
    rw [show (p.c.k ∘ fun z => z+x)=(p'.c.k ∘ fun z => z+y) from funext h,mul_one] at d
    rw [mul_one] at b
    rw [Radius.stress,Radius.stress,h,d.unique b]
  apply le_antisymm
  · have k := s (p.o-x)
    rw [sub_add_cancel] at k
    exact k.trans_le (p'.peak _)
  have k := s (p'.o-y)
  rw [sub_add_cancel] at k
  exact k.symm.trans_le (p.peak _)

theorem Family.same_peak {q : ℝ} (f : Family q) {p p' : Profile} {t : ℝ}
    (i : f.Models p) (j : f.Models p') (h : Returns p t) (k : Returns p' t) :
    p.H=p'.H := by
  obtain ⟨_,_,a,_,r⟩ := f.identifies i h
  obtain ⟨_,_,b,_,s⟩ := f.identifies j k
  exact peak_eq_of_shift (x:=p.arcAt (a.time 0)) (y:=p'.arcAt (b.time 0))
    fun u => (r.shifted u).trans (s.shifted u).symm

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.peak_eq_of_shift
#print axioms ClosedSimilarity.Limits.Branch.Family.same_peak

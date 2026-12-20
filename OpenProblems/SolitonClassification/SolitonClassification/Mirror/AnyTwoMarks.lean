import SolitonClassification.Mirror.RotationOrder

/-! # Every mirror profile has exactly two marks in each least support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem mirror_period {p : Profile} {s : ℝ} (e : MirrorPoint p.X s) (t : ℝ) :
    MirrorPoint p.X t ↔ Function.Periodic p.c.k (2*(t-s)) := by
  rw [mirror_iff_even]
  have u (x : ℝ) : p.c.k (2*s-x)=p.c.k x := by
    simpa only [show s-(x-s)=2*s-x by ring,add_sub_cancel] using e.even (x-s)
  constructor
  · intro v x
    rw [show x+2*(t-s)=t+(t-(2*s-x)) by ring,←v,sub_sub_cancel,u]
  intro v x
  rw [show t+x=(2*s-(t-x))+2*(t-s) by ring,v,u]

theorem IndexOf.marks {p : Profile} {s L : ℝ} {d : ℕ} (h : IndexOf p L d)
    (e : MirrorPoint p.X s) :
    Ico s (s+L) ∩ {t | MirrorPoint p.X t}=({s,s+L/2}:Set ℝ) := by
  have b := h.least.1.1
  have z := h.least.1.2
  ext t
  simp only [mem_inter_iff,mem_ofPred_eq,mem_Ico,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨⟨i,k⟩,v⟩
    have q := (mirror_period e t).mp v
    by_cases g : s=t
    · exact .inl g.symm
    have y := h.least.2 (show 2*(t-s)∈Times p from ⟨by linarith [i.lt_of_ne g],q⟩)
    right
    by_contra f
    have l : 0<2*(t-s)-L := by
      rcases y.eq_or_lt with u|u
      · exact (f (by linarith)).elim
      linarith
    have a := h.least.2 (show 2*(t-s)-L∈Times p from ⟨l,q.sub_period z⟩)
    linarith
  rintro (rfl|rfl)
  · exact ⟨⟨le_rfl,by linarith⟩,e⟩
  refine ⟨⟨by linarith,by linarith⟩,(mirror_period e _).mpr ?_⟩
  rw [show 2*(s+L/2-s)=L by ring]
  exact z

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.mirror_period
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.IndexOf.marks

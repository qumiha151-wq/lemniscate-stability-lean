import SolitonClassification.Counting.NarrowPoints

/-! # Classify crossings by their sine on arbitrary translates of a physical period. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

structure AngleCount (N M : ℕ) (p : Profile) (K : ℝ) : Prop extends CrossingCount N M p where
  small : (narrow p K).ncard=if Even N then M else 0
  precise : ∀ s t : ℝ, s<t → t<s+p.c.period → p.X s=p.X t →
    ((p.X s∈narrow p K ↔ sineAt p s t<K⁻¹) ∧
      (p.X s∈narrow p K → K⁻¹≤twoThirds p.H*sineAt p s t ∧ twoThirds p.H*sineAt p s t≤K))


variable {p : Profile} {g : p.slow.Chart} {N M : ℕ} {d K s t : ℝ}
    (w : BandGrid g d N M K)
include w

theorem BandGrid.physical (h : Grid g d N M) (j : 0<N) (v : Periods N M p)
    (c : 0<K) (z : K^2<twoThirds p.H) : AngleCount N M p K := by
  have r := v.toCounted.runs g
  have u := h.count j v
  refine ⟨u,w.narrow_count h j r v.prime c z,?_⟩
  intro s t i l m
  have a : Collision p (rep p s) (rep p t) :=
    ⟨rep_mem _ _,rep_mem _ _,fun e => i.ne (rep_injective p s ⟨le_rfl,i.trans l⟩ ⟨i.le,l⟩ e),
      by rwa [rep_X,rep_X]⟩
  have b := u.double.small (K:=K) a
  have e : sineAt p (rep p s) (rep p t)=sineAt p s t := by rw [sineAt,rep_T,rep_T,sineAt]
  rw [rep_X,e] at b
  refine ⟨b,fun q => ?_⟩
  rw [←e]
  exact w.bounds h j r v.prime c z a (e.symm ▸ b.mp q)

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.BandGrid.physical

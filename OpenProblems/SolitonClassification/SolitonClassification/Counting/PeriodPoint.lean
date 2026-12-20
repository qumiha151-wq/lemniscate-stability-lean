import SolitonClassification.Counting.GridThreshold

/-! # Canonical physical parameters modulo one full period -/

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

def domain (p : Profile) := Ico 0 p.c.period
def rep (p : Profile) := toIcoMod p.c.period_pos 0

variable {p : Profile}

theorem rep_mem (p : Profile) (x : ℝ) : rep p x∈domain p := by
  simpa only [zero_add] using! toIcoMod_mem_Ico p.c.period_pos 0 x

theorem rep_fixed {x : ℝ} (h : x∈domain p) : rep p x=x :=
  (toIcoMod_eq_self p.c.period_pos).mpr (by rwa [zero_add])

theorem rep_equal {x y : ℝ} : rep p x=rep p y ↔ ∃ j : ℤ, y-x=j*p.c.period := by
  simp only [rep,toIcoMod_eq_toIcoMod,zsmul_eq_mul]

theorem rep_injective (p : Profile) (a : ℝ) :
    InjOn (rep p) (Ico a (a+p.c.period)) := by
  intro x i y j e
  have v := congrArg (toIcoMod p.c.period_pos a) e
  rwa [rep,toIcoMod_toIcoMod,toIcoMod_toIcoMod,(toIcoMod_eq_self _).mpr i,
    (toIcoMod_eq_self _).mpr j] at v

theorem rep_periodic {α : Type} {f : ℝ → α} (h : Function.Periodic f p.c.period) (x : ℝ) :
    f (rep p x)=f x := by
  obtain ⟨_,z,y⟩ := (toIcoMod_eq_iff p.c.period_pos).mp
    (show toIcoMod p.c.period_pos 0 x=rep p x from rfl)
  exact (h.zsmul z (rep p x)).symm.trans (congrArg f y.symm)

@[simp] theorem rep_X (p : Profile) (x : ℝ) : p.X (rep p x)=p.X x :=
  rep_periodic p.c.lowBendingCurve.curve_periodic x

@[simp] theorem rep_T (p : Profile) (x : ℝ) : p.T (rep p x)=p.T x :=
  rep_periodic p.c.lowBendingCurve.tangent_periodic x

theorem transverse_distinct {x y : ℝ} (h : Transverse p x y) : rep p x≠rep p y := by
  intro i
  have w := congrArg p.T i
  rw [rep_T,rep_T] at w
  apply h
  rw [w,wedge_eq]
  ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.rep_equal
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.rep_injective
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.rep_X
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.rep_T
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.transverse_distinct

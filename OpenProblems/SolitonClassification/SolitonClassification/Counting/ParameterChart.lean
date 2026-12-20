import SolitonClassification.Counting.PeriodPoint

/-! # Any half-open phase period parametrizes the physical period bijectively -/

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

variable {p : Profile} (g : p.slow.Chart)

def lengthPoint (d x : ℝ) := arclength g (arcTime p d x)
def parameter (d x : ℝ) := rep p (lengthPoint g d x)

theorem length_point_inc (d : ℝ) : StrictMono (lengthPoint g d) := by
  intro x y i
  exact arclength_order g (add_lt_add_left (time_strict p i) d)

theorem length_point_onto (d : ℝ) : Function.Surjective (lengthPoint g d) := by
  intro y
  obtain ⟨t,h⟩ := arclength_range g y
  have k : windowTime p ((t-d)*p.H/√2)=t-d := by
    have q := p.Hp
    unfold windowTime
    field_simp
  exact ⟨(t-d)*p.H/√2,by rw [lengthPoint,arcTime,k,sub_add_cancel,h]⟩

variable {M : ℕ} (v : p.Runs g p.length M)
include v

theorem length_point_period (d x : ℝ) :
    lengthPoint g d (x+waves M)=lengthPoint g d x+p.c.period := by
  rw [lengthPoint,lengthPoint,arcTime,arcTime,time_add,time_waves,add_right_comm,
    arclength_period g v]

theorem parameter_chart (d a : ℝ) :
    BijOn (parameter g d) (Ico a (a+waves M)) (domain p) := by
  let F := lengthPoint g d
  let I := Ico a (a+waves M)
  let J := Ico (F a) (F a+p.c.period)
  have h (x) : F x∈J ↔ x∈I := by
    unfold J I F
    rw [←length_point_period g v,mem_Ico,mem_Ico,(length_point_inc g d).le_iff_le,
      (length_point_inc g d).lt_iff_lt]
  refine ⟨fun x _ => rep_mem p _,?_,?_⟩
  · intro x i y j e
    exact (length_point_inc g d).injective (rep_injective p (F a)
      ((h x).mpr i) ((h y).mpr j) e)
  intro y k
  obtain ⟨x,u⟩ := length_point_onto g d (toIcoMod p.c.period_pos (F a) y)
  change F x=_ at u
  refine ⟨x,(h x).mp (by rw [u];exact toIcoMod_mem_Ico ..),?_⟩
  change toIcoMod p.c.period_pos 0 (F x)=y
  rw [u,toIcoMod_toIcoMod]
  exact rep_fixed k

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.parameter_chart

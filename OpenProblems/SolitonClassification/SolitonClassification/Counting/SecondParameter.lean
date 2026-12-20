import SolitonClassification.Counting.FirstParameter

/-! # Represent the second physical parameter in a nearest-turn strip -/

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

def otherParam (d : ℝ) (N M k : ℕ) (y : ℝ) :=
  parameter g (secondStart (p:=p) d N M k) (-y)

theorem other_param (d : ℝ) (N M k : ℕ) (y : ℝ) :
    otherParam g d N M k y=parameter g d (waves (advance N M k)-y) := by
  unfold otherParam parameter secondStart lengthPoint arcTime
  rw [time_sub,time_waves]
  congr 2
  simp only [windowTime,mul_neg,neg_mul]
  ring

theorem other_cover {M : ℕ} (v : p.Runs g p.length M) {N : ℕ} (i : 0<N) (d : ℝ)
    {z : ℝ} (h : z∈domain p) :
    ∃ k : Fin N, ∃ y∈strip N M k, otherParam g d N M k y=z := by
  have b := waves_pos (show 0<M from v.positive)
  have a : (0:ℝ)<N := by exact_mod_cast i
  have u : 0<stride N M := div_pos b a
  let r := -(stride N M/2)
  obtain ⟨w,j,e⟩ := (parameter_chart g v d r).surjOn h
  have f : (N:ℝ)*stride N M=waves M := mul_div_cancel₀ _ a.ne'
  rw [←f] at j
  obtain ⟨k,l⟩ := divide_period u j
  refine ⟨k,waves (advance N M k)-w,?_,?_⟩
  · rw [←slot_iff,sub_sub_cancel,slot]
    unfold r at l
    exact ⟨by linarith [l.1],by linarith [l.2]⟩
  · rw [other_param,sub_sub_cancel,e]

theorem diagonal_point {N M : ℕ} {d x y : ℝ} (h : -y=x+span) :
    otherParam g d N M 0 y=parameter g (arcTime p d span) x := by
  unfold otherParam secondStart parameter lengthPoint arcTime
  rw [h,time_add,zero_advance,Cycles.duration,Nat.cast_zero,zero_mul,zero_add,add_assoc]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.other_cover
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.diagonal_point

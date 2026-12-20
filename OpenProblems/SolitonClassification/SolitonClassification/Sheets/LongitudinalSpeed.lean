import SolitonClassification.Sheets.AlongAxis

/-! # The body equations cancel to the exact projected plane velocity -/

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
def axisRate (α : ℝ) (z h : Frame) :=
  h.1.2/(2*√z.1.2)*(z.1.1.1*cos (z.2-α)-z.1.1.2*sin (z.2-α))+
  √z.1.2*((h.1.1.1*cos (z.2-α)+z.1.1.1*(-sin (z.2-α)*h.2))-
    (h.1.1.2*sin (z.2-α)+z.1.1.2*(cos (z.2-α)*h.2)))

theorem along_rate (α : ℝ) {x : ℝ → Frame} {v : Frame} {s : Set ℝ} {t : ℝ}
    (i : 0<(x t).1.2) (h : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun u => longitudinalAt α (x u)) (axisRate α (x t) v) s t := by
  have a : HasDerivWithinAt (fun r => (x r).1.1.1) v.1.1.1 s t := h.fst.fst.fst
  have b : HasDerivWithinAt (fun r => (x r).1.1.2) v.1.1.2 s t := h.fst.fst.snd
  have c : HasDerivWithinAt (fun r => (x r).1.2) v.1.2 s t := h.fst.snd
  have d : HasDerivWithinAt (fun r => (x r).2) v.2 s t := h.snd
  have f := d.sub_const α
  exact (c.sqrt i.ne').mul ((a.mul f.cos).sub (b.mul f.sin))

theorem axis_scale (α : ℝ) (z h : Frame) (r : ℝ) :
    axisRate α z (r • h)=r*axisRate α z h := by
  simp only [axisRate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem axis_instant (α θ m : ℝ) {z : Frame} (i : 0<z.1.2) :
    axisRate α z (instantaneous m 0 0 z θ)=
      √z.1.2*m*(atPhase Selected.u θ*cos (z.2-α)+atPhase vW θ*sin (z.2-α)) := by
  simp only [instantaneous,sample,axisRate,X₁,X₂,B₂,at_sub,at_add,at_scale,at_neg,
    zero_mul,add_zero,neg_zero]
  have s := Real.sqrt_pos.mpr i
  field_simp
  ring_nf
  rw [Real.sq_sqrt i.le]
  ring

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.axis_instant

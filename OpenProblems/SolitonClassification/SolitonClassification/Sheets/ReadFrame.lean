import SolitonClassification.Sheets.LiftedField

/-! # Evaluate the lifted field both before and after averaging -/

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
theorem read_at (r : Sampler Wave ℝ) (j : Index) (s θ : ℝ)
    (e : ∀ f, r.pick j s f=atPhase f θ)
    (H ε a b : ℝ) (z : Frame) (i : ((((H,ε),a,b):Control),z)∈tube) :
    (read4 r).pick j s (force4 (((H,ε),a,b),z))=
      instantaneous (H/(z.1.2+ε*atPhase (fast z.1.1.1 z.1.1.2) θ)) a b z θ := by
  have k : embed (((H,ε),a,b),z.1)∈Reflection.region := i
  let v := force4 (((H,ε),a,b),z)
  change (((r.pick j s v.1.1.1,r.pick j s v.1.1.2),r.pick j s v.1.2),r.pick j s v.2)=_
  simp only [e,v,force4,Function.comp_apply,withAngle,forget,force3,weigh3,waves3,
    at_mul,at_add,at_scale,clock_at k,instantaneous,sample]
  exact Prod.ext rfl (by rw [div_eq_inv_mul (atPhase _ _) 2,div_eq_mul_inv 1];simp only [one_mul];rfl)

theorem read_avg (θ H s : ℝ) {z : Frame} (k : 0<z.1.2) :
    (read4 (turnSampler θ)).pick ⊤ s (force4 (center H,z))=
      avgVelocity (H/z.1.2) z := by
  apply Prod.ext (averaged H k s)
  change avg (Reflection.clock (embed (center H,z.1))*((1/2:ℝ) • B₂ z.1.1.1 z.1.1.2))=_
  rw [show embed (center H,z.1)=((H,0),lift z.1) from rfl,clock_zero H (z:=lift z.1) k,
    smul_mul_assoc,one_mul,map_smul,map_smul,Response.heading_mean]
  simp only [lift,avgVelocity,smul_eq_mul]
  ring

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.read_at
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.read_avg

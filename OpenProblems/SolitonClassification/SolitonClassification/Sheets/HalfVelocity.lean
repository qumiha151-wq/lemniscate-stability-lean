import SolitonClassification.Sheets.SeparateMeans

/-! # A common averaged half-wave increment even with variable generator coefficients -/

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
def widthTime := span*√2

def driftHalf (a : Defects) (z : Frame) : Frame :=
  let x := z.1.1.1
  let y := z.1.1.2
  let m := widthTime/z.1.2
  (((m*(γ+(x^2-y^2)/3+a.1*γ),m*(2*x*y/3+a.2*γ)),m*(-z.1.2*(2*x/3))),
    m*(-y/3))

def halfVelocity (z : Frame) := avgVelocity (widthTime/z.1.2) z

theorem drift_zero : driftHalf 0=halfVelocity := by
  ext <;> simp [driftHalf,halfVelocity,avgVelocity,vector]

theorem common_mean {θ : ℝ} (k : Zero θ) (a : Defects) {z : Frame} (h : 0<z.1.2) :
    frozen (probe θ span) (windowForce span ((0,a),z)) 1=driftHalf a z := by
  have s : Reflection.clock (embed (((span*√2,0),a),z.1))=
      (widthTime/z.1.2) • (1:Wave) := clock_zero _ (z:=lift z.1) h
  rw [component_avg]
  simp only [windowForce,qualify,force4,Function.comp_apply,withAngle,forget,force3,
    weigh3,waves3,s,smul_mul_assoc,one_mul,map_smul,map_add,smul_eq_mul,
    (k.body _ _).1,(k.body _ _).2,(k.spin _ _).1,(k.spin _ _).2,
    k.shape.1,k.shape.2,mul_zero,zero_add,add_zero,driftHalf]
  exact Prod.ext rfl (by dsimp;ring)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.common_mean

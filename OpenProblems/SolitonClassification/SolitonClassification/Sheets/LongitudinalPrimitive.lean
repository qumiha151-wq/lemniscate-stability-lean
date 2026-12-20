import SolitonClassification.Sheets.LongitudinalForce

/-! # An exact longitudinal primitive and the signed coefficient at a curvature zero -/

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
def boundaryTerm (θ t : ℝ) :=
  waveAngle (probeAt θ t)+readCos θ t*readV θ t-widthTime*t*readU θ t

theorem boundary_d (θ t : ℝ) :
    HasDerivAt (boundaryTerm θ)
      (widthTime*(readU θ t*(readV θ t^2-readCos θ t^2)-widthTime*t*readV θ t)) t := by
  have a := (wave_heading_d (probeAt θ t)).comp t
    (((hasDerivAt_id' t).const_mul span).add_const θ)
  have b := (wave_d _ _ u_d θ t).mul (wave_d _ _ Selected.v_d θ t)
  apply ((a.add b).sub ((hasDerivAt_const_mul widthTime).mul (wave_d _ _ U_d θ t))).congr_deriv
  simp only [G,at_mul,at_neg,readCos,readV,readU,widthTime,probeAt]
  ring

def correction (θ : ℝ) (z : Frame) (t : ℝ) :=
  factor z*(boundaryTerm θ t-boundaryTerm θ 0)

def coefficient (θ : ℝ) (z : Frame) := π*z.1.1.2*atPhase vW θ/(3*z.1.2*√z.1.2)

theorem correction_d {θ : ℝ} (k : Zero θ) {z : Frame} (i : 0<z.1.2) (t : ℝ) :
    HasDerivAt (correction θ z) (speedCorrection θ z t-speedCorrection (θ+span) z t) t := by
  rw [speed_gap k i,mul_assoc]
  exact ((boundary_d θ t).sub_const _).const_mul _

theorem Zero.cos_zero {θ : ℝ} (k : Zero θ) : atPhase Selected.u θ=0 := by
  have b := U_sq θ
  rw [k] at b
  linarith

theorem boundary_gap {θ : ℝ} (k : Zero θ) (z : Frame) :
    correction θ z 1-correction θ z 0=2*coefficient θ z := by
  simp only [correction,sub_self,mul_zero,sub_zero,boundaryTerm,probeAt,mul_one,zero_add,
    readCos,readU,add_comm span θ,k.cos_zero,k.next.cos_zero,
    show atPhase U (θ+span)=0 from k.next,zero_mul,add_zero]
  rw [k.turn]
  unfold coefficient factor
  ring
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.correction_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.boundary_gap

import SolitonClassification.Sheets.WaveDistance

/-! # Exact half increments of the longitudinal coordinate -/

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

theorem travel_half (x : ℝ) : travel (x+span)=travel x+span*γ := by
  have d (s : ℝ) : HasDerivAt (fun t => travel (t+span)-travel t) 0 s := by
    apply (((travel_d _).comp s ((hasDerivAt_id' s).add_const span)).sub
      (travel_d s)).congr_deriv
    simp [span,(half_motion s).1]
  have h (s : ℝ) := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) s 0
  have a := h span
  have b := h x
  have r : travel cycle=cycle*γ := by
    have e := excess_p 0
    simp only [zero_add] at e
    simp [travel,e,show excess 0=0 by simp [excess]]
  simp only [zero_add,travel_zero,show span+span=cycle by unfold span;ring] at a b
  linarith [show span*γ=cycle*γ/2 by unfold span;ring]

theorem travel_edge : travel crest=cycle*γ/4 := by
  have h := travel_half (-crest)
  rw [show -crest+span=crest by rw [span_eq];ring,travel_odd] at h
  unfold span at h
  linarith

theorem travel_shift (a : ℝ) (j : ℤ) :
    travel (a+j*cycle)=travel a+j*(cycle*γ) := by
  have h := excess_p.zsmul j a
  rw [zsmul_eq_mul] at h
  unfold travel
  rw [h]
  ring

theorem travel_other (a : ℝ) : travel (-a-span)= -travel a-cycle*γ/2 := by
  have h := travel_half (-a-span)
  rw [sub_add_cancel,travel_odd] at h
  unfold span at *
  linarith

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.travel_half
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.travel_edge
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.travel_shift

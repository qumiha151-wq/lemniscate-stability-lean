import SolitonClassification.Sheets.SeparationTheorem

/-! # The rising cell and its two endpoints -/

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

open BernoulliGeometry in
theorem arc_odd (s : ℝ) : arc (-s)= -arc s := by
  have d (x : ℝ) : HasDerivAt (fun t => arc (-t)+arc t) 0 x := by
    apply (((arc_deriv _).comp x (hasDerivAt_id' x).neg).add (arc_deriv x)).congr_deriv
    simp [speed,root]
  apply eq_neg_of_add_eq_zero_left
  simpa using is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) s 0

theorem span_eq : span=2*crest := by
  have h := arc_shift_pi (-(π/2))
  rw [arc_odd,show -(π/2)+π=π/2 by ring] at h
  unfold span crest
  linarith

theorem crest_positive : 0<crest := by
  have h := span_eq
  unfold span at h
  linarith [cycle_pos]

theorem origin_data : M 0=0 ∧ V 0=1 := by
  exact ⟨by simp [M,BernoulliGeometry.height],V_at_start⟩

theorem origin_symmetry (x : ℝ) : M (-x)= -M x ∧ V (-x)=V x := by
  have h : M (-x+span)=M x ∧ V (-x+span)= -V x := by
    simpa only [Phased.phase,one_mul,show -(x-crest)+crest= -x+span by rw [span_eq];ring,
      sub_add_cancel] using Phased.wave_reverse 1 (x-crest)
  rw [show M (-x+span)= -M (-x) from (half_motion _).1,
    show V (-x+span)= -V (-x) from (half_motion _).2] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.span_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.origin_symmetry

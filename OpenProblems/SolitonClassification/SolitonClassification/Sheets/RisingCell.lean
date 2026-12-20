import SolitonClassification.Sheets.CellOrigin

/-! # Vertical velocity inside a rising cell -/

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
theorem rising {x : ℝ} (h : x∈Ioo (-crest) crest) : 0<V x := by
  have c : 0<cos (BernoulliGeometry.angle x) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · rw [←arc_strictMono.lt_iff_lt,arc_odd,arc_angle]
      exact h.1
    · rw [←arc_strictMono.lt_iff_lt,arc_angle]
      exact h.2
  unfold V BernoulliGeometry.slope
  positivity

theorem rise_strict : StrictMonoOn M (Icc (-crest) crest) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) M_c.continuousOn
  simp only [interior_Icc]
  exact fun x i => by rw [(M_d x).deriv];exact rising i

theorem zero_rise {x : ℝ} (h : x∈Icc (-crest) crest) : M x=0 ↔ x=0 := by
  have b := crest_positive
  conv_lhs => rhs;rw [←origin_data.1]
  exact rise_strict.injOn.eq_iff h ⟨by linarith,b.le⟩

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.rising
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.zero_rise

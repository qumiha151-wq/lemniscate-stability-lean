import SolitonClassification.Gap.NetDrift

/-! # The relative return defect normalized by the actual signed turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def slopeGap := 3*beta drift/8

theorem slopeGap_pos : 0<slopeGap := div_pos (mul_pos (by norm_num) beta_pos) (by norm_num)

theorem slopeGap_eq (k : ℝ) (h : k≠0) :
    3*defect drift k/((k^2:ℝ):ℂ)^2=(slopeGap:ℂ)*Complex.I := by
  have j : (k:ℂ)≠0 := by exact_mod_cast h
  rw [defect,slopeGap]
  push_cast
  field_simp

namespace Directed
variable {s : Support} (d : Directed s)
include d


theorem residue_bound {k ε : ℝ} (i : 0<ε)
    (b : ∀ t∈Icc 0 s.l, ‖s.error k t‖≤ε) : ‖s.residue k‖≤3*ε := by
  have h := d.compare i.le (right_mem_Icc.mpr s.lp.le) (d.net_d k) b
  rw [d.net_return,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm] at h
  exact le_of_mul_le_mul_right h (abs_pos.mpr d.nonzero)

end Directed

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem residue : Tendsto (fun n => (s n).residue k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  have i := div_pos h (show (0:ℝ)<4 by norm_num)
  filter_upwards [a.frozen _ i] with n v
  rw [dist_zero_right]
  linarith only [h,(a.directed n).residue_bound i v]

theorem quotient : Tendsto (fun n => (s n).quotient) atTop (𝓝 ((slopeGap:ℂ)*Complex.I)) := by
  have e : ((k^2:ℝ):ℂ)^2≠0 := pow_ne_zero _ (by exact_mod_cast pow_ne_zero 2 a.nonzero)
  have l := a.initial.ofReal.pow 2
  have h := (a.residue.add_const (3*defect drift k)).div l e
  rw [zero_add,slopeGap_eq _ a.nonzero] at h
  apply h.congr'
  filter_upwards [l.eventually_ne e] with n i
  simp only [Pi.div_apply,Support.residue,sub_add_cancel]
  exact mul_div_cancel_right₀ _ i

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.quotient
#print axioms ClosedSimilarity.Limits.Selected.Gap.slopeGap_pos

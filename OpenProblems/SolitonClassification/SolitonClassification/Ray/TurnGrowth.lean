import SolitonClassification.Ray.TurnBounds

/-! # Positive projection and linear escape throughout the transition -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Turn

variable {x : Shot} {L R q c : ℝ} (h : Turn x L R q c)
include h

theorem drop {s : ℝ} (j : s ∈ Icc (R^3) (edge R c)) :
    6*threshold q*R^5 + c*R^6*(s-R^3) ≤ x.drop s :=
  (h.zone.sub le_rfl j.2).growth j.1 h.one h.width.pos h.width.bound
    h.width.small h.width.gain h.mark.drop_start

theorem strict {s : ℝ} (j : s ∈ Icc (R^3) (edge R c)) : 0 < x.drop s := by
  have a := h.width.pos.trans_le h.width.bound
  have p := h.pos
  have w := h.width.pos
  exact (add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) (sub_nonneg.mpr j.1))).trans_le (h.drop j)

theorem stress {s : ℝ} (j : s ∈ Icc (R^3) (edge R c)) :
    3*threshold q*R^2 + c/2*R^3*(s-R^3) ≤ ‖x.S s‖ :=
  (h.zone.sub le_rfl j.2).positive_stress j.1 h.one h.width.pos h.width.bound
    h.width.small h.width.gain h.mark.drop_start

theorem phase_safe {s : ℝ} (j : s ∈ Icc (R^3) (edge R c)) : 0 < ‖x.S s‖ := by
  have p := h.pos
  have a := h.width.pos.trans_le h.width.bound
  have w := h.width.pos
  exact (add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) (sub_nonneg.mpr j.1))).trans_le (h.stress j)

theorem entry_time {t : ℝ} (i : t ∈ Icc 0 (c/4)) : R^3*(1+t) ∈ Icc (R^3) (edge R c) := by
  have j := pow_nonneg h.pos.le 3
  unfold edge
  constructor <;> linarith only [mul_le_mul_of_nonneg_left i.1 j,mul_le_mul_of_nonneg_left i.2 j]

theorem linear {t : ℝ} (i : t ∈ Icc 0 (c/4)) :
    3*threshold q/R^4 + c/2*t ≤ ‖x.force R (1+t)‖ := by
  have r := h.pos
  have d := h.stress (h.entry_time i)
  rw [Shot.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r]
  rw [le_div_iff₀ (by positivity : 0 < R^6)]
  field_simp
  linarith only [d]

end Turn

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Turn.strict
#print axioms ClosedSimilarity.Limits.Ray.Turn.stress
#print axioms ClosedSimilarity.Limits.Ray.Turn.linear

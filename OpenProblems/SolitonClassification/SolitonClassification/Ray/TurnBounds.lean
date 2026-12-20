import SolitonClassification.Ray.ExitScale

/-! # The actual trajectory stays in the radial band during a fixed scaled interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
structure Turn (x : Shot) (L R q c : ℝ) : Prop where
  mark : Mark x L R q
  width : Width q c
  large : Large L c R
  initial : |x.F 0| ≤ 1

def edge (R c : ℝ) := R^3 + (c/4)*R^3

namespace Turn

variable {x : Shot} {L R q c : ℝ} (h : Turn x L R q c)
include h

theorem one : 1 ≤ R := by linarith [h.mark.start,h.mark.order]
theorem pos : 0 < R := zero_lt_one.trans_le h.one

theorem order : R^3 ≤ edge R c :=
  le_add_of_nonneg_right (by have := h.pos; have := h.width.pos; positivity)

theorem close {s : ℝ} (j : s ∈ Icc (R^3) (edge R c)) :
    ‖x.X s - (R:ℂ)^3*unitDir (x.bearing R)‖ ≤ R^3/4 := by
  have e := h.mark.tracking h.large.twice h.initial (R^3) (right_mem_Icc.mpr (pow_nonneg h.pos.le 3))
  rw [Complex.ofReal_pow] at e
  apply (norm_sub_le_norm_sub_add_norm_sub _ (x.X (R^3)) _).trans
  have v := j.2
  unfold edge at v
  linarith only [v,e,h.large.track,x.unit_speed j.1,
    mul_le_mul_of_nonneg_right (h.width.bound.trans h.width.small) (pow_nonneg h.pos.le 3),
    pow_nonneg h.pos.le 3]

theorem radius {s : ℝ} (j : s ∈ Icc (R^3) (edge R c)) :
    R^3/2 ≤ ‖x.X s‖ ∧ ‖x.X s‖ ≤ 2*R^3 := by
  have b := (abs_norm_sub_norm_le _ _).trans (h.close j)
  rw [norm_mul,unit_norm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos] at b
  constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,pow_nonneg h.pos.le 3]

theorem zone : Band x (R^3) (R^3) (edge R c) c := by
  have p := h.pos
  refine ⟨by positivity,fun _ j => h.radius j,?_⟩
  intro s j
  have b := Shot.stress_lip j.1 (fun t i => (h.radius ⟨i.1,i.2.trans j.2⟩).2)
  have y := x.jet_stress p (h.mark.within _ (right_mem_Icc.mpr h.mark.order))
  have k := j.2
  unfold edge at k
  linarith only [b,y,mul_le_mul_of_nonneg_left k (pow_nonneg p.le 3),
    mul_le_mul_of_nonneg_left h.large.speed (sq_nonneg R)]

end Turn

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Turn.close
#print axioms ClosedSimilarity.Limits.Ray.Turn.zone

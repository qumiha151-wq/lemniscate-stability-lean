import SolitonClassification.Ray.DepartureData

/-! # Angular momentum for an open trajectory emerging from zero stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem fixed_tail {b : ℝ} {f : ℝ → ℂ}
    (d : ∀ t ∈ Ioc 0 b, HasDerivAt f 0 t) (a) (i : a ∈ Ioc 0 b) : f b = f a := by
  have g (t) (j : t ∈ Icc a b) := d t ⟨i.1.trans_le j.1,j.2⟩
  exact constant_of_has_deriv_right_zero (fun t j => (g t j).continuousAt.continuousWithinAt)
    (fun t j => (g t (Ico_subset_Icc_self j)).hasDerivWithinAt) b (right_mem_Icc.mpr i.2)

theorem fixed_from_zero {b : ℝ} {f : ℝ → ℂ} (p : 0 < b) (c : Continuous f)
    (d : ∀ t ∈ Ioc 0 b, HasDerivAt f 0 t) : f b = f 0 := by
  have e : closure (Ioc 0 b) ⊆ {t | f b = f t} :=
    closure_minimal (fun a i => fixed_tail d a i) (isClosed_eq continuous_const c)
  rw [closure_Ioc p.ne] at e
  exact e (left_mem_Icc.mpr p.le)

namespace Departure

variable {z : ℕ → Motion} {Y W : ℝ → ℂ} (h : Departure z Y W)
include h

theorem yc : Continuous Y := continuous_of_focus h.conv.pos
theorem wc : Continuous W := continuous_of_focus h.conv.stress

theorem companion_cont : Continuous (companion W) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases i : W t = 0
  · rw [ContinuousAt,companion_zero i,tendsto_zero_iff_norm_tendsto_zero]
    have a := (h.wc.norm.sqrt.continuousAt (x:=t)).tendsto.const_mul (3*omega0)
    simp only [i,norm_zero,Real.sqrt_zero,mul_zero] at a
    simp only [companion_norm,radius]
    exact a
  exact (h.conv.companion_d (norm_pos_iff.mpr i)).continuousAt

theorem area_zero {b : ℝ} (p : 0 < b) (v : ∀ t ∈ Ioc 0 b, 0 < ‖W t‖) :
    area Y W b = 0 := by
  have c : Continuous (area Y W) := (h.yc.mul (Complex.continuous_conj.comp h.companion_cont)).sub
    (h.companion_cont.mul (Complex.continuous_conj.comp h.yc))
  rw [fixed_from_zero p c (by
    intro t j
    have a := h.conv.position_d (v t j)
    have d := h.conv.companion_d (v t j)
    apply ((a.mul d.star).sub (d.mul a.star)).congr_deriv
    simp only [Complex.star_def,map_mul,map_neg,Complex.conj_ofReal]
    ring)]
  simp [area,companion_zero h.zero]

end Departure

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Departure.area_zero

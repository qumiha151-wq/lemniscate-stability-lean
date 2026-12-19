import SolitonClassification.Limits.FullRevolution

/-! # The global limiting ellipse in principal-axis coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def Ellipse (Y W : ℝ → ℂ) : Prop :=
  0 < ‖Y 0‖ ∧ ‖Y 0‖ ≤ 3*omega0 ∧ ‖companion W 0‖=3*omega0 ∧
  inner ℝ (companion W 0) (Y 0)=0 ∧
  StrictMono (angleFrom W 0) ∧ Function.Surjective (angleFrom W 0) ∧
  ∀ t, 0<‖W t‖ ∧
    Y t=Y 0*cos (angleFrom W 0 t)+companion W 0*sin (angleFrom W 0 t) ∧
    companion W t=companion W 0*cos (angleFrom W 0 t)-Y 0*sin (angleFrom W 0 t)

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem central_area (p : Y 0≠0) : area Y W 0≠0 := by
  intro k
  have h := a.orthogonal
  rw [Complex.inner] at h
  have e := Complex.add_conj (Y 0*conj (companion W 0))
  rw [map_mul,starRingEnd_self_apply,h,mul_zero,Complex.ofReal_zero] at e
  rw [area,sub_eq_zero] at k
  rw [mul_comm (conj (Y 0)),←k] at e
  have q := norm_pos_iff.mp (show 0<‖companion W 0‖ by rw [a.major];have := omega0_pos; positivity)
  exact (mul_ne_zero p (show conj (companion W 0) ≠ 0 by simpa using q))
    (by linear_combination (1/2)*e)

theorem ellipse (p : Y 0≠0) : Ellipse Y W := by
  have k := a.whole a.peak_pos (a.central_area p)
  obtain ⟨m,e⟩ := a.full_angle k
  have g (t : ℝ) : t∈spanAt W 0 := k.symm ▸ mem_univ t
  refine ⟨norm_pos_iff.mpr p,?_,a.major,a.orthogonal,m,e,
    fun t => ⟨active (g t),a.formula a.peak_pos (g t)⟩⟩
  obtain ⟨t,b⟩ := e (π/2)
  have h := a.upper t
  rw [(a.formula a.peak_pos (g t)).2,b,cos_pi_div_two,sin_pi_div_two,
    Complex.ofReal_zero,Complex.ofReal_one,mul_zero,mul_one,zero_sub,norm_neg] at h
  exact h
end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.ellipse

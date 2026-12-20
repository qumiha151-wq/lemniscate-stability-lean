import SolitonClassification.Transverse.TransverseConstant

/-! # Distance to the negative real axis at fixed stress magnitude -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def skew (w : ℂ) : ℝ := ‖w + (‖w‖ : ℂ)‖

theorem skew_le (w : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    skew w ≤ 2 * dist (-(a : ℂ)) w := by
  rw [dist_comm, dist_eq_norm, two_mul]
  have e : ‖w + (‖w‖ : ℂ)‖ ≤ ‖w - -(a : ℂ)‖ + ‖((‖w‖ - a : ℝ) : ℂ)‖ := by
    have h : w + (‖w‖ : ℂ) = (w - -(a : ℂ)) + ((‖w‖ - a : ℝ) : ℂ) := by push_cast; ring
    rw [h]
    exact norm_add_le _ _
  apply e.trans
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add le_rfl (by simpa [abs_of_nonneg ha] using abs_norm_sub_norm_le w (-(a : ℂ)))

theorem skew_conj (w : ℂ) : skew (conj w) = skew w := by
  unfold skew
  simpa only [map_add, Complex.conj_ofReal, Complex.norm_conj] using
    Complex.norm_conj (w + (‖w‖ : ℂ))

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem stress_at (s : ℝ) : ∃ u ∈ Icc 0 (1+p.t),
    skew (p.z.x.S s / (p.z.R : ℂ)^6) = skew (p.z.x.force p.z.R u) := by
  have g : Function.Periodic p.z.x.S p.length := fun s => (p.closes s).2.2
  obtain ⟨a,i,e⟩ := g.exists_mem_Ico p.length_pos s 0
  obtain ⟨b,j,v⟩ : ∃ b ∈ Icc 0 p.half,
      skew (p.z.x.S s / (p.z.R : ℂ)^6) = skew (p.z.x.S b / (p.z.R : ℂ)^6) := by
    rw [e]
    rcases le_total a p.half with r|r
    · exact ⟨a,⟨i.1,r⟩,rfl⟩
    have : a < 0 + 2*p.half := i.2
    refine ⟨p.length-a,⟨by unfold length; linarith,by unfold length;linarith⟩,?_⟩
    rw [(p.mirror a).2.2]
    have h := (skew_conj (p.z.x.S a / (p.z.R : ℂ)^6)).symm
    rw [map_div₀,map_pow,Complex.conj_ofReal] at h
    exact h
  have r := p.z.pos
  refine ⟨b/p.z.R^3,⟨div_nonneg j.1 (by positivity),?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < p.z.R^3),mul_comm]
    exact j.2
  rw [Shot.force,mul_div_cancel₀ _ (by positivity : p.z.R^3 ≠ 0)]
  exact v

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.skew_le
#print axioms ClosedSimilarity.Limits.Ray.Trip.stress_at

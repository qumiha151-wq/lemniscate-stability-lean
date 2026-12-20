import SolitonClassification.Ray.TravelBounds

/-! # Locating the stress maximum and comparing with the parabolic return wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def topHeight := 1/(3*γ)
theorem top_pos : 0 < topHeight := by unfold topHeight;have := γ_pos; positivity

theorem height_id (t : ℝ) : waveHeight t = topHeight - γ/3*(t-center)^2 := by
  have p := γ_pos
  unfold center topHeight waveHeight
  field_simp
  ring

theorem height_le (t : ℝ) : waveHeight t ≤ topHeight := by
  rw [height_id]
  have := γ_pos
  exact sub_le_self _ (by positivity)

theorem height_mid : waveHeight center = topHeight := by simp [height_id]

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem half_peak : ∃ s ∈ Icc 0 p.half, p.profile.H = ‖p.z.x.S s‖ := by
  have g : Function.Periodic p.z.x.S p.length := fun s => (p.closes s).2.2
  obtain ⟨s,i,e⟩ := g.exists_mem_Ico p.length_pos p.profile.o 0
  rw [p.peak_eq,e]
  rcases le_total s p.half with b|b
  · exact ⟨s,⟨i.1,b⟩,rfl⟩
  have u : s < 0 + 2*p.half := i.2
  refine ⟨p.length-s,⟨by unfold length; linarith,by unfold length;linarith⟩,?_⟩
  simp [(p.mirror s).2.2]

theorem peak_point : ∃ u ∈ Icc 0 (1+p.t),
    p.profile.H/p.z.R^6 = ‖p.z.x.force p.z.R u‖ := by
  obtain ⟨s,i,e⟩ := p.half_peak
  have r := p.z.pos
  refine ⟨s/p.z.R^3,⟨div_nonneg i.1 (by positivity),?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < p.z.R^3),mul_comm]
    exact i.2
  rw [Shot.force,mul_div_cancel₀ _ (by positivity : p.z.R^3 ≠ 0),
    norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,e]

theorem wave_lower : ‖p.z.motion.W p.t‖ ≤ p.profile.H/p.z.R^6 := by
  rw [Run.motionW,Shot.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.z.pos]
  exact div_le_div_of_nonneg_right (p.peak_le _) (pow_nonneg p.z.pos.le _)

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.peak_point

import SolitonClassification.Reflection.ReflectedDilation

/-! # A globally invertible arclength clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

theorem speed_bounds :
    ∃ b c, 0<b ∧ ∀ s : ℝ, b≤p.speed s ∧ p.speed s≤c := by
  have k : (Icc (0:ℝ) 2).Nonempty := ⟨0,by norm_num⟩
  obtain ⟨t,_,h⟩ := isCompact_Icc.exists_isMinOn k p.speed_c.continuousOn
  obtain ⟨r,_,g⟩ := isCompact_Icc.exists_isMaxOn k p.speed_c.continuousOn
  refine ⟨p.speed t,p.speed r,p.speed_pos t,fun s => ?_⟩
  obtain ⟨n,y,_⟩ := existsUnique_add_zsmul_mem_Ico (show (0:ℝ)<2 by norm_num) s 0
  rw [zero_add] at y
  rw [←p.speed_p.zsmul n s]
  exact ⟨h (Ico_subset_Icc_self y),g (Ico_subset_Icc_self y)⟩

theorem arclength_exists : ∃ g : ℝ ≃o ℝ, ∀ s, g s=cumulative p.speed s := by
  obtain ⟨_,_,i,k⟩ := p.speed_bounds
  exact real_clock (cumulative_d p.speed_c) i (fun s => (k s).1)

def clock := p.arclength_exists.choose
def parameter := p.clock.symm
def length := p.clock 2

theorem clock_eq (s : ℝ) : p.clock s=cumulative p.speed s := p.arclength_exists.choose_spec s
theorem clock_zero : p.clock 0=0 := by simp [p.clock_eq,cumulative]
theorem length_pos : 0<p.length := p.clock_zero ▸ p.clock.strictMono (show (0:ℝ)<2 by norm_num)
theorem clock_d (s : ℝ) : HasDerivAt p.clock (p.speed s) s := by
  rw [show ⇑p.clock=cumulative p.speed from funext p.clock_eq]
  exact cumulative_d p.speed_c s
theorem parameter_zero : p.parameter 0=0 := p.clock.symm_apply_eq.mpr p.clock_zero.symm
theorem parameter_d (s : ℝ) : HasDerivAt p.parameter (p.speed (p.parameter s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse p.parameter.continuous.continuousAt (p.clock_d _)
    (p.speed_pos _).ne' (Eventually.of_forall p.clock.apply_symm_apply)

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.parameter_d

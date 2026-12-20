import SolitonClassification.Ray.ClockRemainder

/-! # Integrated oscillator density along the limiting parabola -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def density (t : ℝ) := √(2*waveHeight t)/2
def mass (t : ℝ) := ∫ s in (0:ℝ)..t, density s

theorem height_nn {t : ℝ} (i : t ∈ Icc 0 endTime) : 0 ≤ waveHeight t := by
  have u := (le_div_iff₀ γ_pos).mp i.2
  unfold waveHeight
  linarith only [mul_le_mul_of_nonneg_left u i.1]

theorem density_cont : Continuous density :=
  ((height_cont.const_mul _).sqrt).div_const _

theorem density_pos {t : ℝ} (i : t ∈ Ioo 0 endTime) : 0 < density t := by
  have h := height_pos i
  unfold density
  positivity

theorem mass_d (t : ℝ) : HasDerivAt mass (density t) t :=
  intervalIntegral.integral_hasDerivAt_right (density_cont.intervalIntegrable _ _)
    (density_cont.stronglyMeasurableAtFilter _ _) (density_cont.continuousAt)

theorem mass_cont : Continuous mass :=
  continuous_iff_continuousAt.mpr (fun t => (mass_d t).continuousAt)

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_strict : StrictMonoOn mass (Icc 0 endTime) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) mass_cont.continuousOn
  intro t i
  rw [interior_Icc] at i
  rw [(mass_d t).deriv]
  exact density_pos i

theorem mass_pos {t : ℝ} (i : t ∈ Ioc 0 endTime) : 0 < mass t := by
  simpa using mass_strict (left_mem_Icc.mpr endTime_pos.le) (Ioc_subset_Icc_self i) i.1

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.mass_strict
#print axioms ClosedSimilarity.Limits.Ray.mass_pos

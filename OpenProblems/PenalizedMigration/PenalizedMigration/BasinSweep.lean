import Mathlib.MeasureTheory.Integral.Prod
import PenalizedMigration.ChargePlane

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! A version of the fundamental theorem for the unnormalised spatial mean.
It uses joint continuity only on a closed rectangle and a time derivative
in its interior in the time coordinate. -/

theorem sweep {t : ℝ} (ht : 0 ≤ t) {F V : ℝ → ℝ → ℂ}
    (c : ContinuousOn (Function.uncurry F) (Icc 0 t ×ˢ (univ : Set ℝ)))
    (v : ContinuousOn (Function.uncurry V) (Icc 0 t ×ˢ (univ : Set ℝ)))
    (d : ∀ u ∈ Ioo 0 t, ∀ x, HasDerivAt (fun s => F s x) (V u x) u) :
    (∫ u in (0:ℝ)..t, ∫ x in (0:ℝ)..period, V u x) =
      (∫ x in (0:ℝ)..period, F t x) - ∫ x in (0:ℝ)..period, F 0 x := by
  have space (u : ℝ) (hu : u ∈ Icc 0 t) : Continuous (F u) :=
    c.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hu,mem_univ _⟩)
  have line (x : ℝ) : (∫ u in (0:ℝ)..t, V u x) = F t x - F 0 x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    · exact c.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hu => ⟨hu,mem_univ x⟩)
    · exact fun u hu => d u hu x
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      exact v.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hu => ⟨hu,mem_univ x⟩)
  have sub : Icc (0:ℝ) t ×ˢ Icc (0:ℝ) period ⊆ Icc 0 t ×ˢ (univ : Set ℝ) :=
    fun _ h => ⟨h.1,mem_univ _⟩
  have int : Integrable (Function.uncurry V)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 period))) := by
    rw [Measure.prod_restrict]
    exact ((v.mono sub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ p => ⟨Ioc_subset_Icc_self p.1,Ioc_subset_Icc_self p.2⟩)
  rw [←intervalIntegral.integral_sub
    ((space t (right_mem_Icc.mpr ht)).intervalIntegrable ..)
    ((space 0 (left_mem_Icc.mpr ht)).intervalIntegrable ..)]
  simp_rw [←line,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le period_pos.le]
  exact integral_integral_swap int

theorem mean_shift (b : ℂ) {F : ℝ → ℂ} (c : Continuous F) :
    (∫ x in (0:ℝ)..period, b + F x) = (period:ℂ)*b + ∫ x in (0:ℝ)..period, F x := by
  rw [intervalIntegral.integral_add intervalIntegrable_const (c.intervalIntegrable ..),
    intervalIntegral.integral_const,sub_zero]
  rfl

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.sweep
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.mean_shift

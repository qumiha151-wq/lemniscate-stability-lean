import Migration.KernelHead
import Migration.KernelTail
import Migration.KernelRecurrence

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


theorem split_I (n : ℕ) :
    I n = 2*((∫ x in (0:ℝ)..1, x^n*Real.exp (-2*x^4)) +
      ∫ x in Ioi (1:ℝ), x^n*Real.exp (-2*x^4)) := by
  have u : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union,mem_Ioi,mem_Ioc]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · linarith
    intro h
    exact (le_or_gt x 1).imp (fun t => ⟨h,t⟩) id
  have d : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h l => not_lt_of_ge h.2 l
  rw [I,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), ← u,
    setIntegral_union d measurableSet_Ioi ((kernel_integrable n).mono_set Ioc_subset_Ioi_self)
      (tail_integrable n)]

theorem moment_zero : I 0 ≤ 1554/1000 := by
  rw [split_I]
  simp only [pow_zero,one_mul]
  linarith only [head_zero_tight,tail_zero]

theorem moment_two : I 2 ≤ 387/1000 := by
  rw [split_I]
  linarith only [head_two_tight,tail_two]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.split_I
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.moment_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.moment_two

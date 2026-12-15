import Migration.KernelFinal

open Set Filter MeasureTheory
open scoped Interval
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes

/-- The compact rectangle supplies a single domination bound for every
Fourier frequency, including the two endpoint time slices. -/
theorem mode_control {u : ℝ → ℝ → ℂ} {a b : ℝ}
    (c : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc 0 period)) :
    (∀ n : ℤ, ContinuousOn (fun s => coeff (u s) n) (Icc a b)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ∀ s ∈ Icc a b, ‖coeff (u s) n‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image c.norm
  have bound (s : ℝ) (hs : s ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc 0 period) :
      ‖u s x‖ ≤ B :=
    hB (mem_image_of_mem _ (show (s,x) ∈ Icc a b ×ˢ Icc 0 period from ⟨hs,hx⟩))
  refine ⟨?_, max 0 B, le_max_left .., fun n s hs =>
    (coeff_bound (bound s hs) n).trans (le_max_right ..)⟩
  intro n
  simp only [coeff_integral]
  refine ContinuousOn.const_smul
    (g := fun s => ∫ x in (0:ℝ)..period, character n x * u s x) (s := Icc a b)
    ?_ (1 / period : ℝ)
  have sub : Ι (0:ℝ) period ⊆ Icc 0 period := by
    simpa only [uIcc_of_le period_pos.le] using (uIoc_subset_uIcc (a:=0) (b:=period))
  intro t ht
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (F := fun s x => character n x * u s x) (bound := fun _ => B)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have cu : ContinuousOn (u s) (Icc 0 period) :=
      c.comp (continuous_const.prodMk continuous_id').continuousOn (fun _ hx => ⟨hs,hx⟩)
    exact (((character_cont n).continuousOn.mul cu).mono sub).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine ae_of_all _ fun x hx => ?_
    rw [norm_mul, show ‖character n x‖ = 1 by rw [character, fourier_apply, Circle.norm_coe],
      one_mul]
    exact bound s hs x (sub hx)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun x hx => ?_
    have cu : ContinuousOn (fun s => u s x) (Icc a b) :=
      c.comp (continuous_id'.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,sub hx⟩)
    exact continuousWithinAt_const.mul (cu t ht)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.mode_control

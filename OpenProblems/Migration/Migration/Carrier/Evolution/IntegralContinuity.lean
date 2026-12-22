import Migration.Carrier.Evolution.FixedInterval

/-! # Continuous dependence of compact interval integrals on parameters and endpoints -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution

variable {P E : Type*} [MetricSpace P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × ℝ → E}

theorem fixed_continuous (c : Continuous F) {a b : ℝ} (h : a ≤ b) :
    Continuous (fun x => ∫ y in a..b, F (x,y)) := by
  simp only [intervalIntegral.integral_of_le h]
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,k⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn c.continuousOn
  apply continuousAt_of_dominated (F := fun x y => F (x,y)) (bound := fun _ => C)
  · exact Filter.Eventually.of_forall fun _ =>
      (c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · apply Filter.Eventually.mono (Metric.closedBall_mem_nhds x zero_lt_one)
    intro p hp
    exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy => k (p,y) ⟨hp,Ioc_subset_Icc_self hy⟩
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun _ =>
      (c.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem affine_integral (f : ℝ → E) (a b : ℝ) :
    (∫ x in a..b, f x) = (b-a) • ∫ r in (0:ℝ)..1, f ((b-a)*r+a) := by
  by_cases h : b-a = 0
  · rw [h,zero_smul,sub_eq_zero.mp h,intervalIntegral.integral_same]
  rw [intervalIntegral.integral_comp_mul_add f h a,mul_zero,zero_add,mul_one,
    sub_add_cancel,smul_inv_smul₀ h]

theorem varying_continuous (c : Continuous F) {a b : P → ℝ} (h : Continuous a)
    (g : Continuous b) : Continuous (fun p => ∫ y in a p..b p, F (p,y)) := by
  have u : Continuous (fun z : P × ℝ => F (z.1,(b z.1-a z.1)*z.2+a z.1)) :=
    c.comp (continuous_fst.prodMk
      ((((g.sub h).comp continuous_fst).mul continuous_snd).add (h.comp continuous_fst)))
  simp_rw [affine_integral (fun y => F (_,y)) (a _) (b _)]
  exact (g.sub h).smul (fixed_continuous u zero_le_one)

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.fixed_continuous
#print axioms MigrationGeometry.Carrier.Evolution.affine_integral
#print axioms MigrationGeometry.Carrier.Evolution.varying_continuous

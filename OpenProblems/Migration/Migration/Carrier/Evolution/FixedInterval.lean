import Migration.Carrier.Evolution.Propagator

/-! # Differentiate through a fixed interval in either orientation for continuous time kernels -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : ℝ × ℝ → E} {a b : ℝ}

theorem fixed_deriv_le (c : Continuous F) (g : Continuous G)
    (d : ∀ t s, HasDerivAt (fun u => F (u,s)) (G (t,s)) t)
    (h : a ≤ b) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in a..b, F (u,s)) (∫ s in a..b, G (t,s)) t := by
  simp only [intervalIntegral.integral_of_le h]
  obtain ⟨C,k⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn g.continuousOn
  have y (u : ℝ) : Continuous (fun s => F (u,s)) :=
    c.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u s => F (u,s)) (F' := fun u s => G (u,s))
    (bound := fun _ => C) (μ := volume.restrict (Ioc a b))
    (Metric.closedBall_mem_nhds t zero_lt_one) _ _ _ _ _ _).2
  · exact Filter.Eventually.of_forall fun u => (y u).aestronglyMeasurable
  · exact (y t).integrableOn_Ioc
  · exact (g.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs u hu =>
      k (u,s) ⟨hu,Ioc_subset_Icc_self hs⟩
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun s u _ => d u s

theorem fixed_deriv (c : Continuous F) (g : Continuous G)
    (d : ∀ t s, HasDerivAt (fun u => F (u,s)) (G (t,s)) t)
    (a b t : ℝ) :
    HasDerivAt (fun u => ∫ s in a..b, F (u,s)) (∫ s in a..b, G (t,s)) t := by
  rcases le_total a b with h | h
  · exact fixed_deriv_le c g d h t
  simpa only [Pi.neg_def,← intervalIntegral.integral_symm] using (fixed_deriv_le c g d h t).neg

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.fixed_deriv

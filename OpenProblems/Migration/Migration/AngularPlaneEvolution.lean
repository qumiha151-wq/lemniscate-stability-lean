import Migration.AngularReconstructedVelocity

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow GeometricRate PhysicalModes

/-- The base point is obtained by integrating its determined native velocity, so
the construction fixes even time-dependent translations of the immersed image. -/
def movingBase (p₀ : ℂ) (a : ℝ) (r : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (t : ℝ) :=
  p₀ + ∫ s in a..t, (r s:ℂ)*velocity (θ s) 0

theorem plane_evolution {a b : ℝ} {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} (S : SmoothNative a b r θ)
    (positive : ∀ t ∈ Icc a b, 0 < r t)
    (baseContinuous : ContinuousOn (fun s => (r s:ℂ)*velocity (θ s) 0) (Icc a b))
    (closedAtLaunch : (∫ x in 0..period, density r θ a x) = 0) (p₀ : ℂ) :
    ∃ X : ℝ → ℝ → ℂ, X a 0 = p₀ ∧
      (∀ t ∈ Icc a b, Function.Periodic (X t) period ∧ ∀ x,
        HasDerivAt (X t) (density r θ t x) x ∧ deriv (X t) x ≠ 0) ∧
      ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => X s x)
        ((r t*tangentRate (θ t) x) • tangent (X t) x - ((r t)^4*force (X t) x) • normal (X t) x) t := by
  let p := movingBase p₀ a r θ
  refine ⟨positionFromPhase p r θ,by simp [positionFromPhase,p,movingBase],?_,?_⟩
  · intro t ht
    obtain ⟨per,d⟩ := reconstruct_closed S p closedAtLaunch ht (positive t ht)
    exact ⟨per,fun x => ⟨(d x).1,by rw [(d x).1.deriv]; exact (d x).2⟩⟩
  · intro t ht x
    apply reconstructed_normal_law S p ht (positive t (Ioo_subset_Icc_self ht)) _ x
    have m := baseContinuous.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Icc t
    have nb : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    rw [nhdsWithin_eq_nhds.mpr nb] at m
    apply (intervalIntegral.integral_hasDerivAt_right _ m (baseContinuous.continuousAt nb)).const_add
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact baseContinuous.mono (Icc_subset_Icc le_rfl ht.2.le)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.plane_evolution

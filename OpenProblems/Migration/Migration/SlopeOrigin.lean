import Migration.SlopeCost

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {I : Set ℝ} (C : SmoothPeriodicImmersion I)

/-- Move the angular origin to remove its tangential velocity. Construct
the primitive only on an interior compact interval. -/
theorem origin {a b : ℝ} (ab : a ≤ b) (sub : Icc a b ⊆ I) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ v ∈ Icc a b,
      HasDerivAt θ (-(C.frameTangential v 0)/speed (C.position v) 0) v := by
  let g := fun v => -(C.frameTangential v 0)/speed (C.position v) 0
  have maps : MapsTo (fun v => (v,(0:ℝ))) (Icc a b) (I ×ˢ univ) :=
    fun _ hv => ⟨sub hv,mem_univ _⟩
  have cc : ContinuousOn (fun v => (v,(0:ℝ))) (Icc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have ve := C.velocity_joint_smooth.continuousOn.comp cc maps
  have ta := C.tangent_joint_smooth.continuousOn.comp cc maps
  have sp := C.speed_joint_smooth.continuousOn.comp cc maps
  have cg : ContinuousOn g (Icc a b) :=
    (ve.inner ta).neg.div sp (fun _ hv => (speed_pos (C.immersion _ (sub hv)) _).ne')
  let u := IccExtend ab (fun v : Icc a b => g v)
  have cu : Continuous u := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp cg)
  let θ := fun v => ∫ x in a..v, u x
  have dt (v : ℝ) : HasDerivAt θ (u v) v :=
    intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable a v)
      cu.stronglyMeasurable.stronglyMeasurableAtFilter cu.continuousAt
  refine ⟨θ,continuous_iff_continuousAt.mpr (fun v => (dt v).continuousAt),?_⟩
  intro v hv
  exact (dt v).congr_deriv (IccExtend_of_mem ab _ hv)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.origin

import Migration.SlopeOrigin

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A two-sided fundamental theorem estimate with a differentiable majorant. -/
theorem compare_change {f B : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (all : ∀ u ∈ Icc a b, DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ B u ∧
      |deriv f u| ≤ deriv B u) : |f b - f a| ≤ B b - B a := by
  have side (g : ℝ → ℝ) (dg : ∀ u ∈ Icc a b, DifferentiableAt ℝ g u ∧
      deriv g u ≤ deriv B u) : g b - g a ≤ B b - B a := by
    have dd (u : ℝ) (hu : u ∈ Icc a b) : DifferentiableAt ℝ (B-g) u :=
      (all u hu).2.1.sub (dg u hu).1
    have mono : MonotoneOn (B-g) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      · exact fun u hu => (dd u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (dd u (interior_subset hu)).differentiableWithinAt
      · intro u hu
        have mem := interior_subset hu
        rw [deriv_sub (all u mem).2.1 (dg u mem).1]
        exact sub_nonneg.mpr (dg u mem).2
    have q := mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
    simp only [Pi.sub_apply] at q
    linarith only [q]
  refine abs_le.mpr ⟨?_,side f (fun v h => ⟨(all v h).1,
    (le_abs_self _).trans (all v h).2.2⟩)⟩
  have s := side (-f) (by
    intro v hv
    refine ⟨(all v hv).1.neg,?_⟩
    rw [(all v hv).1.hasDerivAt.neg.deriv]
    exact (neg_le_abs _).trans (all v hv).2.2)
  simp only [Pi.neg_apply] at s
  linarith

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.compare_change

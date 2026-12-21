import PenalizedMigration.Carrier.PhysicalContinuity

/-! # A closed-slab uniqueness lemma for reconstructed scalar and vector paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}

theorem same_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} (a : ContinuousOn f (Icc 0 h)) (b : ContinuousOn g (Icc 0 h))
    (u : f 0 = g 0) (d : ∀ t ∈ Ioo 0 h, ∃ w, HasDerivAt f w t ∧ HasDerivAt g w t)
    {t : ℝ} (i : t ∈ Icc 0 h) : f t = g t := by
  have e (s : ℝ) (j : s ∈ Ioo 0 t) : HasDerivAt (f - g) 0 s := by
    obtain ⟨w,l,r⟩ := d s ⟨j.1,j.2.trans_le i.2⟩
    exact (l.sub r).congr_deriv (sub_self _)
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le i.1
    ((a.sub b).mono (Icc_subset_Icc_right i.2)) e (intervalIntegrable_const (c:=(0:E)))
  rw [intervalIntegral.integral_zero,Pi.sub_apply,Pi.sub_apply,u,sub_self,sub_zero] at k
  exact sub_eq_zero.mp k.symm

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.same_path

import PenalizedMigration.Carrier.ModalIntegral

/-! # Sample the periodic remainder while retaining the full angle inside the force -/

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
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ}
namespace Reference
variable (p : Reference h m θ)

def datum (t : ℝ) := realData (remainder m θ t) (p.periodic t) (p.regular t)

def samples : SmoothSlab h :=
  restrictSlab (fun t x => (remainder m θ t x:ℂ)) (Complex.continuous_ofReal.comp p.renorm)
    (fun t x => congrArg Complex.ofReal (p.periodic t x))
    (fun t => (Complex.ofRealCLM.contDiff.comp (p.regular t)).of_le (by decide))
    p.continuous_fourth

theorem sample_angle (t : Icc (0:ℝ) h) :
    reconstructedAngle p.samples.spectrum t = fun s => (remainder m θ t s:ℂ) := by
  symm
  exact Field.angle_of_weighted_coeff _ _ _
    (Complex.continuous_ofReal.comp (p.regular t).continuous)
    (fun s => congrArg Complex.ofReal (p.periodic t s)) (fun _ => rfl)

theorem sample_force (t : Icc (0:ℝ) h) (n : ℤ) :
    coeff (fun s => (phaseNonlin (θ t) s:ℂ)) n = unforced m p.samples.spectrum n t := by
  have eq : (fun s => (phaseNonlin (θ t) s:ℂ)) =
      Field.field (unforced m p.samples.spectrum) t := by
    funext s
    rw [unforced_field m (p.regular t) (p.sample_angle t),restore]
  rw [eq]
  exact Field.coeff_field _ _ _

theorem mild (hh : 0 < h) :
    heat h (p.datum 0) + lift hh (unforced m p.samples.spectrum) = p.samples.spectrum := by
  apply mode_to_mild hh _ _ _ (fun _ => rfl)
  intro n s hs
  have e (t : ℝ) (ht : t ∈ Ioo 0 h) :
      IccExtend hh.le (p.samples.spectrum n) t = p.datum t n := by
    rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)]
    rfl
  have a : IccExtend hh.le (unforced m p.samples.spectrum n) s =
      coeff (fun x => (phaseNonlin (θ s) x:ℂ)) n := by
    rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]
    exact (p.sample_force _ n).symm
  rw [e s hs,a]
  apply (p.data_deriv n hs).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact e t ht

end Reference

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Reference.sample_force
#print axioms MigrationGeometry.Carrier.Winding.Reference.mild

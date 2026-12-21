import PenalizedMigration.Carrier.ReferenceSpectrum

/-! # Every classical free angle path supplies the base solution required by the inverse theorem -/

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

theorem base (hh : 0 < h) :
    Solution hh m (start (p.datum 0) 0) (p.samples.spectrum,0) := by
  have mean : meanSpec (0:Spectrum h) = 0 := (multiplierCLM h keep keep_small).map_zero
  have z (x : Spectrum h) : product 0 x = 0 := by
    change productCLM h 0 x = _
    rw [map_zero]
    rfl
  apply of_fixed
  · change heat h (p.datum 0) + lift hh (unforced m p.samples.spectrum +
      product (meanSpec (0:Spectrum h)) (correction m p.samples.spectrum)) = _
    rw [mean,z,add_zero]
    exact p.mild hh
  have a : scalar m (p.samples.spectrum,0) = 0 := by
    simp only [scalar,mean,z,smul_zero]
  change heatLinear h ((0:ℝ) • unitData) + liftLinear hh _ = 0
  rw [a,zero_smul,map_zero,map_zero,add_zero]

theorem reference_angle (hh : 0 < h) (t : ℝ) (ht : t ∈ Icc 0 h) :
    angle m (nativePhase hh p.samples.spectrum t) = θ t := by
  have k : nativePhase hh p.samples.spectrum t = remainder m θ t := by
    funext s
    rw [nativePhase,projIcc_of_mem hh.le ht,p.sample_angle]
    rfl
  rw [k,restore]

include p in
theorem deform (hh : 0 < h) : ∃ A M, Family h m θ A M := by
  apply family (pf := p.periodic 0) (sf := p.regular 0) (p.base hh)
  exact fun t ht => ⟨p.reference_angle hh t ht,rfl⟩

end Reference

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Reference.base
#print axioms MigrationGeometry.Carrier.Winding.Reference.deform

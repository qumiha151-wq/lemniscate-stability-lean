import PenalizedMigration.Carrier.AffineJets

/-! # The ratio of the scalar coefficient to the squared physical radius is constant -/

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
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family

variable (p : Family h m θ A M)
include p

theorem scale_cont (r a : ℝ) : ContinuousOn (scaleR r (A a) (M a)) (Icc 0 h) :=
  (p.radius 0 r).regular.continuous_time (a,0)

theorem scale_rate (r a : ℝ) {t : ℝ} (ht : t∈Ioo 0 h) :
    HasDerivAt (scaleR r (A a) (M a))
      (-scaleR r (A a) (M a) t * Charge.drift (A a t) (M a t)) t := by
  have d := (mean_jets (p.jets 0).1 (p.jets 0).2).regular.primitiveT_rate (a,0) t ht
  apply (d.neg.exp.const_mul r).congr_deriv
  change r * (Real.exp (-(∫ u in (0:ℝ)..t, Charge.drift (A a u) (M a u))) * -Charge.drift (A a t) (M a t)) = _
  unfold scaleR
  ring

/-- The ratio μ/ρ² is constant, so the recovered equation has a fixed
physical length penalty for the entire trajectory. -/
theorem conserved {r : ℝ} (hr : 0 < r) (a : ℝ) {t : ℝ} (ht : t∈Icc 0 h) :
    M a t = (M a 0 / r^2) * scaleR r (A a) (M a) t ^ 2 := by
  let R := scaleR r (A a) (M a)
  have pos (s : ℝ) : 0 < R s := mul_pos hr (Real.exp_pos _)
  let f := fun s => M a s / R s^2
  have c : ContinuousOn f (Icc 0 h) :=
    (p.coeff.continuous_time (a,0)).div ((p.scale_cont r a).pow 2)
      (fun s _ => (sq_pos_of_pos (pos s)).ne')
  have deriv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f 0 s := by
    have i : s∈Ioo 0 h := ⟨hs.1,hs.2.trans_le ht.2⟩
    apply (((p.flow a s i).2).div ((p.scale_rate r a i).pow 2)
      (sq_pos_of_pos (pos s)).ne').congr_deriv
    simp only [Pi.pow_apply]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (c.mono (Icc_subset_Icc_right ht.2)) deriv (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at eq
  have b := sub_eq_zero.mp eq.symm
  unfold f R at b
  simp only [scaleR,intervalIntegral.integral_same,neg_zero,Real.exp_zero,mul_one] at b
  exact (div_eq_iff (sq_pos_of_pos (pos t)).ne').mp b

theorem scale_free (r : ℝ) {t : ℝ} (ht : t∈Icc 0 h) :
    scaleR r (A 0) (M 0) t = radiusFromPhase r θ t := by
  unfold scaleR radiusFromPhase
  congr 3
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  obtain ⟨q,v⟩ := p.free u ⟨hu.1,hu.2.trans ht.2⟩
  simp only [Charge.drift,q,v,zero_mul,add_zero]

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.conserved
#print axioms MigrationGeometry.Carrier.Winding.Family.scale_free

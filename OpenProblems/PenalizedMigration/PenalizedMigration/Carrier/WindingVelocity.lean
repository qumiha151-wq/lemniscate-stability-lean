import PenalizedMigration.Carrier.ClosingWinding

/-! # The physical force in the equal-speed gauge of arbitrary winding -/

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

open Flow
variable (p : Family h m θ A M)
include p

theorem native_law (b : ℂ) {r : ℝ} (hr : 0<r) (a : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 h) (x : ℝ) :
    let X := Charge.plane b r (A a) (M a)
    let R := scaleR r (A a) (M a) t
    let lam := M a 0 / r^2
    HasDerivAt (fun u => X u x)
      ((R*tangential (A a t) (M a t) x) • tangent (X t) x -
        (R^4*(force (X t) x - lam * curvature (X t) x)) • normal (X t) x) t := by
  let X := Charge.plane b r (A a) (M a)
  let R := scaleR r (A a) (M a) t
  obtain ⟨tan,nor⟩ := geometric_frame (γ:=X t) (p.smooth a t) (scale_pos hr (A a) (M a) t)
    (fun y => (slice_derivative p b r a t y).deriv) x (M a 0 / r^2)
  rw [←p.conserved hr a (Ioo_subset_Icc_self ht)] at nor
  apply (plane_rate p b r a ht x).congr_deriv
  simp only [X,motion,normal,tan,nor,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  ring

theorem native_regular (b : ℂ) {r : ℝ} (hr : 0<r) (a t : ℝ) :
    ContDiff ℝ ∞ (Charge.plane b r (A a) (M a) t) ∧
      ∀ x, deriv (Charge.plane b r (A a) (M a) t) x ≠ 0 := by
  have d := slice_derivative p b r a t
  constructor
  · apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (d x).differentiableAt,?_⟩
    rw [show deriv (Charge.plane b r (A a) (M a) t)=_ from funext fun x => (d x).deriv]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (p.smooth a t)).mul contDiff_const))
  · intro x
    rw [(d x).deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos hr _ _ t).ne') (Complex.exp_ne_zero _)

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.native_law
#print axioms MigrationGeometry.Carrier.Winding.Family.native_regular

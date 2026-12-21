import PenalizedMigration.Carrier.AffineRadius

/-! # A free angle trajectory with a fixed jump supplies a periodic unknown -/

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

structure Reference (h m : ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (θ t)
  jump : ∀ t x, θ t (x+period) = θ t x + m*period
  joint : ∀ j, Continuous (fun z : ℝ × ℝ => iteratedDeriv j (θ z.1) z.2)
  rate : ∀ t ∈ Ioo 0 h, ∀ x, HasDerivAt (fun u => θ u x) (phaseRate (θ t) x) t

def remainder (m : ℝ) (θ : ℝ → ℝ → ℝ) (t x : ℝ) := θ t x - m*x

theorem restore (m : ℝ) (θ : ℝ → ℝ → ℝ) (t : ℝ) :
    angle m (remainder m θ t) = θ t := by
  funext x
  rw [angle,remainder,sub_add_cancel]

namespace Reference

variable (p : Reference h m θ)
include p

theorem cont : Continuous (Function.uncurry θ) := by
  change Continuous (fun z : ℝ × ℝ => θ z.1 z.2)
  simpa only [iteratedDeriv_zero] using p.joint 0

theorem renorm : Continuous (Function.uncurry (remainder m θ)) :=
  p.cont.sub (continuous_const.mul continuous_snd)

theorem periodic (t : ℝ) : Function.Periodic (remainder m θ t) period := by
  intro x
  rw [remainder,remainder,p.jump,mul_add]
  ring

theorem regular (t : ℝ) : ContDiff ℝ ∞ (remainder m θ t) :=
  (p.smooth t).sub (contDiff_const.mul contDiff_id)

theorem fourth (t : ℝ) : iteratedDeriv 4 (remainder m θ t) = iteratedDeriv 4 (θ t) := by
  rw [← angle_d4 m ((p.regular t).differentiable (by decide)),restore]

theorem complex_fourth (s : ℝ) : iteratedDeriv 4 (fun x => (remainder m θ s x:ℂ)) =
    fun x => ((iteratedDeriv 4 (θ s) x:ℝ):ℂ) := by
  rw [cast_angular_jet ((p.regular s).of_le (by decide)) le_rfl,p.fourth]

theorem continuous_fourth : Continuous (fun z : ℝ × ℝ =>
    iteratedDeriv 4 (fun x => (remainder m θ z.1 x:ℂ)) z.2) := by
  simp_rw [p.complex_fourth]
  exact Complex.continuous_ofReal.comp (p.joint 4)

end Reference

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Reference.periodic
#print axioms MigrationGeometry.Carrier.Winding.Reference.fourth

import Migration.ScalarAnchor
import Migration.ScalarRates

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle



theorem upper_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ → E} (su : ContDiff ℝ ∞ u) (a s : ℝ) :
    HasDerivAt (fun b => ∫ x in a..b, u x) (u s) s :=
  intervalIntegral.integral_hasDerivAt_right (su.continuous.intervalIntegrable ..)
    su.continuous.stronglyMeasurable.stronglyMeasurableAtFilter su.continuous.continuousAt

theorem smooth_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ → E} (su : ContDiff ℝ ∞ u) (a : ℝ) :
    ContDiff ℝ ∞ (fun s => ∫ x in a..s, u x) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s => (upper_primitive su a s).differentiableAt,?_⟩
  rwa [funext fun s => (upper_primitive su a s).deriv]

/-- A path of angles on one normalized time interval. The physical
scale, center and time coordinate will be recovered by integration. -/
structure AngularPiece where
  S : ℝ
  f : ℝ → ℝ → ℝ
  size : 0 < S
  sf : ContDiff ℝ ∞ (Function.uncurry f)
  pf : ∀ s, Function.Periodic (f s) period
  nc : ∀ s ∈ Icc 0 S, ∃ x y, f s x ≠ f s y

namespace AngularPiece

/-- Physical data at the right endpoint, with log scale relative to eight. -/
structure Datum where
  ℓ : ℝ
  C : ℂ

def seed : Datum := ⟨0,Complex.I*(9/40)⟩

variable (p : AngularPiece) (d : Datum)

theorem small (s : ℝ) (hs : s ∈ Icc 0 p.S) : ‖centreDir p.f s‖ < 1 :=
  mean_strict (p.sf.continuous.comp (continuous_const.prodMk continuous_id))
    (centre_avg p.f s) (p.pf _) (p.nc s hs)

def logScale (s : ℝ) : ℝ := d.ℓ + ∫ u in p.S..s, logRate (p.f u)

def radius (s : ℝ) : ℝ := 8 * Real.exp (p.logScale d s)

theorem radius_pos (s : ℝ) : 0 < p.radius d s := by unfold radius; positivity

theorem smooth_log : ContDiff ℝ ∞ (p.logScale d) :=
  contDiff_const.add (smooth_primitive (logRate_smooth p.sf) p.S)

theorem smooth_radius : ContDiff ℝ ∞ (p.radius d) :=
  contDiff_const.mul (p.smooth_log d).exp

theorem dlog (s : ℝ) : HasDerivAt (p.logScale d) (logRate (p.f s)) s :=
  (upper_primitive (logRate_smooth p.sf) p.S s).const_add _

theorem dradius (s : ℝ) :
    HasDerivAt (p.radius d) (p.radius d s * logRate (p.f s)) s := by
  apply ((p.dlog d s).exp.const_mul 8).congr_deriv
  rw [radius,mul_assoc]

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.upper_primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.smooth_primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.small
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.radius_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.smooth_log
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.smooth_radius
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.dlog
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.dradius

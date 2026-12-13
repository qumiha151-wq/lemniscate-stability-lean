import Migration.ScalarChain
import Migration.ScalarForce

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


namespace AngularPiece


variable (p : AngularPiece)

/-- Reverse velocity in units of the instantaneous radius. -/
def localVelocity (s x : ℝ) : ℂ :=
  -centerRate (p.f s) + (logRate (p.f s):ℂ)*centeredPrimitive (p.f s) x +
    deriv (fun u => centeredPrimitive (p.f u) x) s

def localMass (s : ℝ) :=
  ∫ x in (0:ℝ)..period,
    (inner ℝ (p.localVelocity s x) (rawNormal p.f s x) -
      rawForce p.f (fun _ => 1) s x)^2 * ‖direction (p.f s x) - centreDir p.f s‖

theorem mass_nonneg (s : ℝ) : 0 ≤ p.localMass s :=
  intervalIntegral.integral_nonneg_of_forall period_pos.le
    (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))

variable (d : Datum) (t : ℝ) (ht : 0 ≤ t)

theorem position (s x : ℝ) :
    (p.panel d t ht).Y s x =
      p.center d s + (p.radius d s:ℂ) * centeredPrimitive (p.f s) x := by
  change atOrigin (p.f s) (p.radius d s) (p.center d s) +
    (p.radius d s:ℂ)*flatPrimitive (p.f s) x = _
  rw [atOrigin,centeredPrimitive]
  ring

theorem velocity (s x : ℝ) :
    HasDerivAt (fun a => (p.panel d t ht).Y a x) (p.radius d s • p.localVelocity s x) s := by
  have c : ContDiff ℝ ∞ (fun u => centeredPrimitive (p.f u) x) :=
    (centeredPrimitive_smooth p.sf).comp (contDiff_id.prodMk contDiff_const)
  simp_rw [position]
  apply ((p.dcenter d s).add ((p.dradius d s).ofReal_comp.mul
    ((c.differentiable (by simp) s).hasDerivAt))).congr_deriv
  simp only [Complex.real_smul,localVelocity,Complex.ofReal_mul]
  ring

/-- Dilation contributes exactly three factors. The normal velocity
scales once and the physical length element once. -/
theorem mass_identity (s : ℝ) :
    (p.panel d t ht).loadMass s = p.radius d s ^ 3 * p.localMass s := by
  have time : deriv (p.panel d t ht).t s = p.radius d s ^ 4 :=
    ((p.delapsed d s).const_add t).deriv
  rw [Panel.loadMass,time,rawMass,localMass,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [show deriv (fun a => rawCurve (p.panel d t ht).f (p.panel d t ht).ρ
      (p.panel d t ht).b a x) s = _ from (p.velocity d t ht s x).deriv]
  simp only [panel,rawForce_scale p.f (p.radius d) s x (p.radius_pos d s), real_inner_smul_left]
  ring

theorem mass_continuous : ContinuousOn p.localMass (Icc 0 p.S) := by
  let P := p.panel seed 0 le_rfl
  have dc := (contDiff_infty_iff_deriv.mp P.st).2.continuous
  have c : ContinuousOn P.loadMass (Icc 0 p.S) :=
    (raw_continuous P.sf P.sr P.sb P.pf P.hr P.small dc.continuousOn).1
  refine (c.div ((p.smooth_radius seed).continuous.pow 3).continuousOn
    (fun s _ => (pow_pos (p.radius_pos seed s) 3).ne')).congr ?_
  intro s _
  change p.localMass s = (p.panel seed 0 le_rfl).loadMass s / p.radius seed s ^ 3
  rw [mass_identity,mul_div_cancel_left₀ _ (pow_pos (p.radius_pos seed s) 3).ne']

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mass_nonneg
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.position
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.velocity
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mass_identity
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mass_continuous

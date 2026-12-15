import Migration.CubicLocal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Discrepancy after projecting the unit-scale angular curve. -/
theorem cubic_cost (p : AngularPiece) (s : ℝ) {G r : ℝ}
    (small : G ≤ 1/100) (cap : ‖centreDir p.f s‖ ≤ G)
    (rp : 0 < r) (t : Panel.Template r (p.f s)) (x : ℝ) :
    |inner ℝ (p.localVelocity s x) (rawNormal p.f s x) - rawForce p.f (fun _ => 1) s x| ≤
      ‖p.localVelocity s x + AngleRecovery.velocity (p.f s) x‖ + G*(185*r^3) := by
  let Y := rawCurve p.f (fun _ => 1) (fun _ => 0) s
  have sm : ContDiff ℝ ∞ (p.f s) := p.sf.comp (contDiff_const.prodMk contDiff_id)
  have vel (y : ℝ) :
      HasDerivAt Y (((1:ℝ):ℂ)*(direction (p.f s y)-centreDir p.f s)) y :=
    (raw_properties p.sf contDiff_const contDiff_const p.pf).2.2.2.2 s y
  have no : normal Y x = rawNormal p.f s x := by
    rw [normal, Flow.tangent, arcDerivative, speed, (vel x).deriv, Complex.real_smul,
      Complex.ofReal_one, one_mul, rawNormal, mul_assoc]
  have fo : force Y x = rawForce p.f (fun _ => 1) s x :=
    label_force zero_lt_one ((cap.trans small).trans_lt (by norm_num)) sm vel x
  have turn (y : ℝ) : HasDerivAt (fun z => direction (p.f s z))
      (((iteratedDeriv 1 (p.f s) y : ℝ) : ℂ)*Complex.I*direction (p.f s y)) y := by
    apply direction_rate
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 y
  have b := cubic_normal (γ:=Y) (T:=fun y => direction (p.f s y))
    (f:=p.f s) (centreDir p.f s) (cap.trans small)
    (fun y => (vel y).deriv) (fun _ => ProjectedAngle.unit_direction _) turn rp t x
    (-(p.localVelocity s x + AngleRecovery.velocity (p.f s) x)) cap
  rw [norm_neg, fo, no] at b
  refine le_trans (le_of_eq ?_) b
  rw [← abs_neg (inner ℝ (p.localVelocity s x) (rawNormal p.f s x) - _)]
  congr 1
  simp only [AngleRecovery.velocity, normalRate, inner_neg_left, inner_add_left,
    real_inner_smul_left]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.cubic_cost

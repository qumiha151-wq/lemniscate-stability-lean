import Migration.ScalarIntegrals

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


variable (p : AngularPiece) (d : Datum)

def center (s : ℝ) : ℂ :=
  d.C - ∫ u in p.S..s, (p.radius d u:ℂ)*centerRate (p.f u)

def elapsed (s : ℝ) : ℝ := ∫ u in (0:ℝ)..s, p.radius d u ^ 4

def finish : Datum := ⟨p.logScale d 0,p.center d 0⟩

theorem center_smooth : ContDiff ℝ ∞ (p.center d) :=
  contDiff_const.sub (smooth_primitive
    ((Complex.ofRealCLM.contDiff.comp (p.smooth_radius d)).mul (centerRate_smooth p.sf)) p.S)

theorem dcenter (s : ℝ) :
    HasDerivAt (p.center d) (-((p.radius d s:ℂ)*centerRate (p.f s))) s :=
  (upper_primitive ((Complex.ofRealCLM.contDiff.comp (p.smooth_radius d)).mul
    (centerRate_smooth p.sf)) p.S s).const_sub _

theorem elapsed_smooth : ContDiff ℝ ∞ (p.elapsed d) :=
  smooth_primitive ((p.smooth_radius d).pow 4) 0

theorem delapsed (s : ℝ) : HasDerivAt (p.elapsed d) (p.radius d s ^ 4) s :=
  upper_primitive ((p.smooth_radius d).pow 4) 0 s

theorem elapsed_pos {s : ℝ} (hs : 0 < s) : 0 < p.elapsed d s := by
  have h : StrictMono (p.elapsed d) := strictMono_of_deriv_pos fun x => by
    rw [(p.delapsed d x).deriv]
    exact pow_pos (p.radius_pos d x) _
  simpa only [elapsed, intervalIntegral.integral_same] using h hs

theorem scale_end : p.logScale d p.S = d.ℓ := by simp [logScale]
theorem center_end : p.center d p.S = d.C := by simp [center]
theorem radius_end : p.radius d p.S = 8 * Real.exp d.ℓ := by rw [radius,scale_end]
theorem elapsed_zero : p.elapsed d 0 = 0 := by simp [elapsed]

/-- All data required for launching genuine flows on an interval are
reconstructed from the angle and the three incoming numbers. -/
def panel (t : ℝ) (ht : 0 ≤ t) : Panel where
  S := p.S
  f := p.f
  ρ := p.radius d
  b s := atOrigin (p.f s) (p.radius d s) (p.center d s)
  t s := t + p.elapsed d s
  size := p.size
  sf := p.sf
  sr := p.smooth_radius d
  sb := atOrigin_smooth p.sf (p.smooth_radius d) (p.center_smooth d)
  st := contDiff_const.add (p.elapsed_smooth d)
  pf := p.pf
  hr s _ := p.radius_pos d s
  small := p.small
  t0 := by simpa only [elapsed_zero,add_zero] using ht
  positive s hs := add_pos_of_nonneg_of_pos ht (p.elapsed_pos d hs.1)

theorem clock (t : ℝ) (ht : 0 ≤ t) : (p.panel d t ht).Clock :=
  fun a _ => (p.delapsed d a).const_add _

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.center_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.dcenter
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.elapsed_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.delapsed
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.elapsed_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.scale_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.center_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.radius_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.elapsed_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.clock

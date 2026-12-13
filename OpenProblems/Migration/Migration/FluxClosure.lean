import Migration.FluxSplit
import Migration.FluxRms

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

open Laurent
variable (p : AngularPiece)

def weightedMean (d : Datum) (s : ℝ) := (p.radius d s:ℂ)*centreDir p.f s

theorem closure_bound (s : ℝ) : ‖p.closureRate s‖ ≤ p.defectSize s := by
  have v : 0 ≤ circleEnergy (p.mismatch s) :=
    mul_nonneg (inv_nonneg.mpr period_pos.le)
      (intervalIntegral.integral_nonneg_of_forall period_pos.le (fun _ => sq_nonneg _))
  exact le_of_sq_le_sq ((le_add_of_nonneg_right v).trans (p.split_energy s)) (Real.sqrt_nonneg _)

theorem closure_smooth : ContDiff ℝ ∞ (centreDir p.f) :=
  (projected_primitive (ρ:=fun _ => 1) (b:=fun _ => 0) p.sf
    contDiff_const contDiff_const p.pf).1

theorem weighted_deriv (d : Datum) (s : ℝ) :
    HasDerivAt (p.weightedMean d) ((p.radius d s:ℂ)*p.closureRate s) s := by
  apply ((p.dradius d s).ofReal_comp.mul
    (p.closure_smooth.differentiable (by simp) s).hasDerivAt).congr_deriv
  rw [closureRate,Complex.ofReal_mul]
  ring

theorem weighted_bound (d : Datum) {A R : ℝ} (a : 0 < A)
    (rms : p.S * (∫ s in (0:ℝ)..p.S, p.defectSize s ^ 2) ≤ A^2)
    (upper : ∀ s ∈ Icc 0 p.S, p.radius d s ≤ R)
    {s : ℝ} (hs : s ∈ Icc 0 p.S) :
    ‖p.weightedMean d s‖ ≤ ‖p.weightedMean d p.S‖ + R*A := by
  have t : Continuous p.closureRate :=
    ((Complex.continuous_ofReal.comp (logRate_smooth p.sf).continuous).mul
      p.closure_smooth.continuous).add (contDiff_infty_iff_deriv.mp p.closure_smooth).2.continuous
  have cont : Continuous (fun u => (p.radius d u:ℂ)*p.closureRate u) :=
    (Complex.continuous_ofReal.comp (p.smooth_radius d).continuous).mul t
  have nn := (p.radius_pos d s).le.trans (upper s hs)
  have m (u : ℝ) (hu : u ∈ Icc s p.S) :
      ‖(p.radius d u:ℂ)*p.closureRate u‖ ≤ R*p.defectSize u := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p.radius_pos d u)]
    exact mul_le_mul (upper u ⟨hs.1.trans hu.1,hu.2⟩) (p.closure_bound u) (norm_nonneg _) nn
  have g := intervalIntegral.integral_mono_on (μ:=volume) hs.2
    (cont.norm.intervalIntegrable ..) ((p.size_cont.const_mul R).intervalIntegrable ..) m
  rw [intervalIntegral.integral_const_mul] at g
  have b := (intervalIntegral.norm_integral_le_integral_norm hs.2).trans g
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => p.weighted_deriv d u)
    (cont.intervalIntegrable ..),norm_sub_rev] at b
  have k := (rms_shift p.size_cont p.size a (le_refl 0) rms).1
  have i := (intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
    (Filter.Eventually.of_forall fun u => (show 0 ≤ p.defectSize u from Real.sqrt_nonneg _))
    (p.size_cont.intervalIntegrable 0 p.S)).trans k
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (b.trans (mul_le_mul_of_nonneg_left i nn)) le_rfl)

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.closure_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.closure_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.weighted_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.weighted_bound

import SolitonClassification.ZeroBernoulliIdentification
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli
open Real Set Metric SolitonClassification.Rotating BernoulliGeometry
open Sixfold.Tape
set_option backward.isDefEq.respectTransparency false

theorem exact_half_length {L : ℝ} (hu : parameters L∈closedBall center radius)
    (h : residual 0 (parameters L)=0) : L=d*(arc (3*π/2)-arc (π/2)) := by
  have pos : 0<L := positive_time hu
  have close : ‖parameters L-center‖≤radius := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu
  have hL := (norm_le_pi_norm (parameters L-center) 2).trans close
  change |L-4.3391787008426892|≤radius at hL
  have lim : L<4.4 := by norm_num [radius,abs_le] at hL;linarith [hL.2]
  have dph (s : ℝ) : HasDerivAt phaseAngle (root (phaseAngle s)/d) s := by
    convert! (angle_deriv (clock s)).comp s (clock_deriv s) using 1
    dsimp only [phaseAngle];ring
  have dif : Differentiable ℝ phaseAngle := fun s=>(dph s).differentiableAt
  have m : StrictMono phaseAngle := strictMono_of_deriv_pos
    (fun s=>by rw [(dph s).deriv];exact div_pos (root_pos _) d_pos)
  have hi : ∀s,deriv phaseAngle s≤2/d := by
    intro s;rw [(dph s).deriv];apply div_le_div_of_nonneg_right _ d_pos.le
    have cs := Real.sin_sq_add_cos_sq (phaseAngle s)
    have rt := root_sq (phaseAngle s)
    nlinarith [sq_nonneg (sin (phaseAngle s))]
  have shift := image_sub_le_mul_sub_of_deriv_le dif hi pos.le
  have zer : phaseAngle 0=π/2 := by simp [phaseAngle,clock]
  rw [zer] at shift
  rw [sub_zero] at shift
  have low : 0<phaseAngle L-π/2 := by have z:=m pos;rw [zer] at z;linarith
  have high : phaseAngle L-π/2<2*π := by
    have b : (2/d)*L<6 := by rw [div_mul_eq_mul_div,div_lt_iff₀ d_pos];linarith [d_interval.1]
    linarith [Real.pi_gt_three]
  have stat : 8*rotatingTrajectory (seed (parameters L)) L 1=0 := congrFun h 0
  rw [trajectory] at stat
  change 8*(v L/8)=0 at stat
  have vz : v L=0 := by linarith
  have cs : cos (phaseAngle L)=0 := by
    unfold v BernoulliGeometry.slope at vz
    have den : 1+cos (phaseAngle L)^2≠0 := by positivity
    field_simp [d_pos.ne',den] at vz;linarith
  have sn : sin (phaseAngle L-π/2)=0 := by simp [sin_sub,cs]
  have eq : phaseAngle L-π/2=π := by
    rcases lt_trichotomy (phaseAngle L-π/2) π with small|e|large
    · have sg:=Real.sin_pos_of_pos_of_lt_pi low small;linarith
    · exact e
    · have sg:=Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr large) (by linarith : phaseAngle L-π/2-π<π)
      simp [sin_sub,sn] at sg
  have key : phaseAngle L=3*π/2 := by linarith
  have ac : arc (phaseAngle L)=arc (π/2)+L/d := arc_angle _
  rw [key] at ac;field_simp [d_pos.ne'] at ac;linarith

#print axioms exact_half_length
end ClosedSimilarity.AxisReturn.ZeroAngle.Bernoulli

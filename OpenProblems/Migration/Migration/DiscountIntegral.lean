import Migration.DiscountMass

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel
namespace Reference
variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {a : ℝ}
  (h : Reference F k a) (e : Errors F k) {i : ℕ} {s : ℝ}
include h e

theorem light : Light (path F) k := by
  intro j hj
  let D := path F j
  let u := credit (path F) k (j+1)
  let m := period * (10^5*u*(k j)^4)^2
  have dc := (contDiff_infty_iff_deriv.mp D.st).2.continuous
  have c : ContinuousOn D.loadMass (Icc 0 D.S) :=
    (raw_continuous D.sf D.sr D.sb D.pf D.hr D.small dc.continuousOn).1
  have bound (s : ℝ) (hs : s ∈ Icc 0 D.S) : D.loadMass s ≤ m := h.load e hj hs
  have z : D.integralMass ≤ D.S*(D.S*m) := by
    unfold integralMass
    apply mul_le_mul_of_nonneg_left _ D.size.le
    have r : IntervalIntegrable D.loadMass volume 0 D.S :=
      c.intervalIntegrable_of_Icc D.size.le
    have g := intervalIntegral.integral_mono_on D.size.le r intervalIntegrable_const bound
    rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at g
  have scale : D.S*(k j)^4 ≤ 1/4 := by
    have b : 1005/1000*D.S*(k j)^4 ≤ 1/4 := h.cap j hj
    linarith only [b]
  let E := Real.exp (charge (path F) k j)
  have bn : u^2*E = (1/10^19)^2 := balance .. 
  have sn := mul_pos D.size (pow_pos (h.kp j hj) 4)
  have pp := period_pos
  have up : period ≤ 7 := by unfold period;linarith only [Real.pi_lt_d4]
  calc
    _ ≤ D.S*(D.S*m)*E := mul_le_mul_of_nonneg_right z (Real.exp_pos _).le
    _ = period*(10^5*(D.S*(k j)^4))^2*(u^2*E) := by unfold m;ring
    _ ≤ 7*(10^5*(1/4))^2*((1:ℝ)/10^19)^2 := by rw [bn]; gcongr
    _ ≤ _ := by norm_num

end Reference

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.light

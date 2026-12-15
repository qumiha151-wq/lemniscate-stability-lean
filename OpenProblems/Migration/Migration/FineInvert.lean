import Migration.FineError

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open AngleRecovery.Parametric

theorem avg_near {u v : ℝ → ℂ} {L : ℝ}
    (cu : Continuous u) (cv : Continuous v) (h : ∀ x ∈ Icc 0 period, ‖u x - v x‖ ≤ L) :
    ‖average u - average v‖ ≤ L := by
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=period)
    (f:=fun x=>u x-v x) (C:=L) (fun x hx=>by
      rw [uIoc_of_le period_pos.le] at hx
      exact h x (Ioc_subset_Icc_self hx))
  rw [sub_zero,abs_of_pos period_pos] at e
  rw [average,average,←smul_sub,←intervalIntegral.integral_sub
    (f:=u) (g:=v) (cu.intervalIntegrable ..) (cv.intervalIntegrable ..),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr period_pos),mul_comm,←div_eq_mul_inv]
  exact (div_le_iff₀ period_pos).mpr e

variable {u : ℝ → ℝ} {p : ℝ → ℂ}

theorem cdir (c : Continuous u) (a : ℝ) : Continuous (seedDir u a) :=
  (cseed c).comp (continuous_const.prodMk continuous_id)

theorem inverse (v : Fits u p) (mneg : (average (shift p)).re ≤ -2/5) {a b : ℝ} (r : |a| ≤ 1/10^5 ∧ average (seedDir u a) = 0) (s : |b| ≤ 1/10^5) :
    |a-b| ≤ 3*‖average (seedDir u b)‖ := by
  let Y := fun (j x : ℝ) => seedDir u j x - (j:ℂ)*shift p x
  have cs (j : ℝ) : Continuous (fun x => (j:ℂ)*shift p x) :=
    continuous_const.mul (cshift v.smooth.continuous)
  have cy (j : ℝ) : Continuous (Y j) := (cdir v.diff.continuous _).sub (cs _)
  have m (j : ℝ) :
      average (Y j) = average (seedDir u j) - (j:ℂ)*average (shift p) := by
    unfold Y average
    rw [intervalIntegral.integral_sub ((cdir v.diff.continuous _).intervalIntegrable ..)
      ((cs _).intervalIntegrable ..),intervalIntegral.integral_const_mul,smul_sub,mul_smul_comm]
  have e := avg_near (cy a) (cy b) (L:=1/10^4*|a-b|)
    (fun x hx => v.secant hx r.1 s)
  have y := norm_sub_norm_le (average (Y a)-average (Y b)+average (seedDir u b))
    (average (seedDir u b))
  rw [add_sub_cancel_right] at y
  have id : average (Y a)-average (Y b)+average (seedDir u b) =
      -((a-b:ℝ):ℂ)*average (shift p) := by
    rw [m,m,r.2,Complex.ofReal_sub]
    ring
  rw [id,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs] at y
  have w := Complex.abs_re_le_norm (average (shift p))
  have lo : 2/5 ≤ ‖average (shift p)‖ := by
    linarith only [w,mneg,neg_le_abs (average (shift p)).re]
  linarith only [abs_nonneg (a-b),e,y,mul_le_mul_of_nonneg_left lo (abs_nonneg (a-b))]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.avg_near
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.inverse

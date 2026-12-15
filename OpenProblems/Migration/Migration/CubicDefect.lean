import Migration.CubicExtension

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open LocalRate

variable {S : ℝ} {F : LocalRate.Series} {p : AngularPiece} {f : ℝ → ℝ → ℝ}

theorem load_at_shift (hS : 0 < S) (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (hf : ∀ s x, f s x = realVal F (1-2*s/S) x + Real.pi)
    (shift : ∀ t, p.f t = f (t+S)) (s x : ℝ) (hx : x ∈ Icc 0 period) :
    realVal (loadS S F) (1-2*s/S) x = S * p.defectAngle (s-S) x := by
  have sm : ContDiff ℝ ∞ (f s) := sf.comp (contDiff_const.prodMk contDiff_id)
  rw [realVal,loadS,val_diffS,val_times,val_times,val_reS,phase_eq sm (hf s) x hx,
    defectAngle,shift_deriv sf shift,shift,sub_add_cancel,time_eq hf]
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,realVal]
  field_simp [hS.ne']
  ring

theorem defect_at_shift (hS : 0 < S) (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (hf : ∀ s x, f s x = realVal F (1-2*s/S) x + Real.pi)
    (shift : ∀ t, p.f t = f (t+S))
    {A : ℝ} (pos : 0 < A) (deg : ∀ z ∈ loadS S F, z.1 ≤ 80) (h : moment (loadS S F) ≤ A^2)
    (s : ℝ) (hs : s ∈ Icc 0 S) : S * p.defectSize (s-S) ≤ 195*A := by
  have u : 2*s/S ≤ 2 := (div_le_iff₀ hS).mpr (by linarith [hs.2])
  have v : 0 ≤ 2*s/S := div_nonneg (by linarith [hs.1]) hS.le
  have e : average (fun x => (realVal (loadS S F) (1-2*s/S) x)^2) =
      (S * p.defectSize (s-S))^2 := by
    rw [mul_pow,p.size_sq,average,average,← mul_div_assoc,← intervalIntegral.integral_const_mul]
    apply congrArg (fun r : ℝ => r/period)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le period_pos.le] at hx
    exact congrArg (fun r : ℝ => r^2) (load_at_shift hS sf hf shift s x hx) |>.trans (mul_pow ..)
  apply le_of_sq_le_sq _ (by positivity)
  exact e.symm.trans_le (moment_peak pos deg h _ ⟨by linarith,by linarith⟩)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.load_at_shift
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.defect_at_shift

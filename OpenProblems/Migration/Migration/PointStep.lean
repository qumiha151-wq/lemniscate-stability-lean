import Migration.PointJet

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel

variable {F : ℕ → AngularPiece} {k : ℕ → ℝ} {i : ℕ} {s : ℝ}

theorem small_trace (e : Errors F k) (cap : BillCap (path F) k)
    (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    (F i).defectSize s ≤ (1/10^15)/(F i).S := by
  have d := e.peak i hi s hs
  have b := mul_le_mul (cap i hi) (upper (path F) k (i+1)) (credit_pos ..).le (by norm_num)
  rw [le_div_iff₀ (F i).size]
  unfold quota at d
  linarith only [b,d]

theorem step_rate (e : Errors F k) (cap : BillCap (path F) k)
    (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S)
    (rad : (F i).radius (input F i) s ≤ 15) {z : ℝ}
    (test : (F i).S * |z + (F i).radius (input F i) s * liftRate ((F i).f s)| ≤ 1/10^6) :
    |(F i).radius (input F i) s * ((F i).localVelocity s 0).im - z| ≤ (2/10^6)/(F i).S := by
  let U := ((F i).localVelocity s 0).im
  let r := (F i).radius (input F i) s
  let V := liftRate ((F i).f s)
  have rp : 0 < r := (F i).radius_pos _ _
  have sp := (F i).size
  have b : |U+V| ≤ 14*((1/10^15)/(F i).S) :=
    rate_error F i (by positivity) (small_trace e cap hi hs)
  have w : |r*(U+V)| ≤ 15*(14*((1/10^15)/(F i).S)) := by
    rw [abs_mul,abs_of_pos rp]
    exact mul_le_mul rad b (abs_nonneg _) (by norm_num)
  have v : |z+r*V| ≤ (1/10^6)/(F i).S := (le_div_iff₀ sp).mpr (by rwa [mul_comm])
  change |r*U-z| ≤ _
  rw [show r*U-z = r*(U+V)-(z+r*V) by ring]
  apply (abs_sub ..).trans
  apply (add_le_add w v).trans
  field_simp
  norm_num

theorem step_mark (e : Errors F k) (cap : BillCap (path F) k)
    (hi : i ≤ 453) (rad : ∀ s ∈ Icc 0 (F i).S, (F i).radius (input F i) s ≤ 15)
    {z : ℝ → ℝ} (dz : ∀ s ∈ Icc 0 (F i).S, DifferentiableAt ℝ z s)
    (test : ∀ s ∈ Icc 0 (F i).S, (F i).S * |deriv z s +
      (F i).radius (input F i) s * liftRate ((F i).f s)| ≤ 1/10^6) :
    mark F i 0 - z 0 ≤ mark F i (F i).S - z (F i).S + 2/10^6 := by
  have d := (convex_Icc (0:ℝ) (F i).S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun s => mark F i s - z s)
    (fun s hs => ((dmark F i s).sub (dz s hs).hasDerivAt).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact step_rate e cap hi hs (rad s hs) (test s hs))
    ⟨le_rfl,(F i).size.le⟩ ⟨(F i).size.le,le_rfl⟩
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (F i).size,
    div_mul_cancel₀ _ (F i).size.ne'] at d
  linarith only [(abs_le.mp d).1]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.small_trace
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.step_rate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.step_mark

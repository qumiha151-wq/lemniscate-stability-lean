import Migration.DiscountClosure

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

theorem defect (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    (F i).defectSize s ≤ 200 * credit (path F) k (i+1) * (k i)^4 := by
  apply le_of_mul_le_mul_left _ (F i).size
  have d := e.peak i hi s hs
  have b : bill (path F) k i = 1005/1000*(F i).S*(k i)^4 := rfl
  rw [quota,b] at d
  have z := mul_nonneg (mul_nonneg (F i).size.le (credit_pos (path F) k (i+1)).le)
    (show 0 ≤ k i ^ 4 from (pow_pos (h.kp i hi) _).le)
  linarith only [d,z]

theorem load (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    (path F i).loadMass s ≤ period * (10^5 * credit (path F) k (i+1) * (k i)^4)^2 := by
  let u := credit (path F) k (i+1)
  have up : 0 < u := credit_pos ..
  have g : 3*u ≤ 1/100 := by unfold u;linarith only [upper (path F) k (i+1)]
  have kp := h.kp i hi
  have mass := (F i).cubic_mass s g (h.close e hi hs) kp ((h.mirror i hi s hs).template kp)
  have ident : (path F i).loadMass s = (F i).radius (input F i) s ^ 3 * (F i).localMass s :=
    (F i).mass_identity (input F i) _ _ s
  have power := pow_le_pow_left₀ ((F i).radius_pos (input F i) s).le (h.radius i hi s hs).2 3
  have bound : (F i).defectSize s + 3*u*(185*(k i)^3) ≤ 340*u*(k i)^4 := by
    have d := mul_le_mul_of_nonneg_right (h.roots i hi).1
      (show 0 ≤ u*(k i)^3 by positivity)
    have a : (F i).defectSize s ≤ 200*u*(k i)^4 := h.defect e hi hs
    linarith only [d,a,mul_pos up (pow_pos kp 4)]
  have pp := period_pos
  have nn : 0 ≤ (F i).defectSize s := Real.sqrt_nonneg _
  rw [ident]
  calc
    _ ≤ 15^3*((1+3*u)*(period*((F i).defectSize s + 3*u*(185*(k i)^3))^2)) :=
      mul_le_mul power mass ((F i).mass_nonneg _) (by norm_num)
    _ ≤ 15^3*(2*(period*(340*u*(k i)^4)^2)) := by
      have gg : 1+3*u ≤ 2 := by linarith only [g]
      gcongr
    _ ≤ _ := by
      change _ ≤ period * (10^5*u*(k i)^4)^2
      linarith only [mul_nonneg pp.le (sq_nonneg (u*(k i)^4))]

theorem small_peak (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    Real.sqrt ((path F i).loadMass s/period)*10^13 ≤ (k i)^4 := by
  have c := credit_pos (path F) k (i+1)
  have b : Real.sqrt ((path F i).loadMass s/period) ≤ 10^5*credit (path F) k (i+1)*(k i)^4 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, (div_le_iff₀ period_pos).mpr ((h.load e hi hs).trans_eq (mul_comm ..))⟩
  have kp := pow_pos (h.kp i hi) 4
  linarith only [b,kp,mul_le_mul_of_nonneg_right (upper (path F) k (i+1)) kp.le]

end Reference

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.defect
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.load
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Reference.small_peak

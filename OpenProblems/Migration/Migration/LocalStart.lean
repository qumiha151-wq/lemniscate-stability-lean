import Migration.LocalTangent
import Migration.ScalarTaylor

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {q : ℝ → ℝ} {W : ℝ → ℂ} {e r : ℝ}

/-- The rotating frame has unit norm on both sides of the midpoint.
Only one unit of normalized time separates a point from that midpoint. -/
theorem time_transport (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (start : ‖W 0 - direction (q 0)‖ ≤ e)
    (err : ∀ y ∈ Icc (-1:ℝ) 1,
      ‖deriv W y - ((deriv q y:ℝ):ℂ)*Complex.I*W y‖ ≤ r)
    (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : ‖W y - direction (q y)‖ ≤ e + r := by
  let R := fun t => direction (-q t)
  let Y := fun t => R t * W t
  let D := fun t => R t * (deriv W t - ((deriv q t:ℝ):ℂ)*Complex.I*W t)
  have hd (t : ℝ) : HasDerivAt Y (D t) t := by
    have hr := ((dq t).hasDerivAt.neg.ofReal_comp.mul_const Complex.I).cexp
    apply (hr.mul (dw t).hasDerivAt).congr_deriv
    dsimp only [R,D,direction,Pi.neg_apply]
    push_cast
    ring
  have unit (t : ℝ) : ‖R t‖ = 1 := dir_unit _
  have rot (t : ℝ) : ‖W t - direction (q t)‖ = ‖Y t - 1‖ := by
    have inv : R t * direction (q t) = 1 := by
      unfold R direction
      rw [← Complex.exp_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,Complex.exp_zero]
    rw [← one_mul ‖W t - direction (q t)‖,← unit t,← norm_mul,mul_sub,inv]
  have bound (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : ‖D t‖ ≤ r := by
    unfold D
    rw [norm_mul,unit,one_mul]
    exact err t ht
  have mv := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) bound (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 1) hy
  rw [sub_zero,Real.norm_eq_abs] at mv
  have d := mv.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (err y hy))
    (abs_le.mpr hy))
  rw [rot] at start ⊢
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub (Y y) (Y 0) 1).trans (add_le_add d start)

theorem time_start (n : ℕ) (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (start : ‖W 0 - taylorDir n (q 0)‖ + |q 0|^n/(n.factorial:ℝ) ≤ e)
    (err : ∀ y ∈ Icc (-1:ℝ) 1,
      ‖deriv W y - ((deriv q y:ℝ):ℂ)*Complex.I*W y‖ ≤ r)
    (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : ‖W y - direction (q y)‖ ≤ e + r := by
  refine time_transport dq dw ?_ err y hy
  apply (norm_sub_le_norm_sub_add_norm_sub _ (taylorDir n (q 0)) _).trans
  rw [norm_sub_rev (taylorDir n (q 0)) (direction (q 0))]
  exact (add_le_add_right (direction_taylor n _) _).trans start

theorem taylor_tail_32 {x : ℝ} (hx : |x| ≤ 4) :
    |x|^32 / ((32:ℕ).factorial:ℝ) ≤ 1/10^15 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 32
  apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (32:ℕ).factorial)).trans
  norm_num [Nat.factorial]

theorem taylor_start_32 (hq : |q 0| ≤ 4)
    (hw : ‖W 0 - taylorDir 32 (q 0)‖ ≤ e) :
    ‖W 0 - direction (q 0)‖ ≤ e + 1/10^15 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (taylorDir 32 (q 0)) _).trans
  rw [norm_sub_rev (taylorDir 32 (q 0)) (direction (q 0))]
  exact add_le_add hw ((direction_taylor 32 _).trans (taylor_tail_32 hq))

theorem time_start_32 (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (hq : |q 0| ≤ 4) (hw : ‖W 0 - taylorDir 32 (q 0)‖ ≤ e)
    (err : ∀ y ∈ Icc (-1:ℝ) 1,
      ‖deriv W y - ((deriv q y:ℝ):ℂ)*Complex.I*W y‖ ≤ r)
    (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖W y - direction (q y)‖ ≤ e + 1/10^15 + r :=
  time_transport dq dw (taylor_start_32 hq hw) err y hy

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.time_transport
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.time_start
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.taylor_tail_32
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.taylor_start_32
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.time_start_32

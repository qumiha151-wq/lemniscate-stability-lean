import Migration.ScalarIntegrals

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
set_option maxHeartbeats 750000

/-- Cubic Bernstein control points with common denominator 10^12. -/
structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Cubic

def eval (u : Cubic) (x : ℝ) : ℝ :=
  ((u.a:ℝ)*(1-x)^3 + 3*(u.b:ℝ)*x*(1-x)^2 +
    3*(u.c:ℝ)*x^2*(1-x) + (u.d:ℝ)*x^3) / 1000000000000

def slope (u : Cubic) (x : ℝ) : ℝ :=
  (3*((u.b:ℝ)-u.a)*(1-x)^2 + 6*((u.c:ℝ)-u.b)*x*(1-x) +
    3*((u.d:ℝ)-u.c)*x^2) / 1000000000000

theorem eval_zero (u : Cubic) : u.eval 0 = (u.a:ℝ) / 1000000000000 := by
  simp [eval]

theorem eval_one (u : Cubic) : u.eval 1 = (u.d:ℝ) / 1000000000000 := by
  simp [eval]

theorem eval_deriv (u : Cubic) (x : ℝ) : HasDerivAt u.eval (u.slope x) x := by
  have h := hasDerivAt_id' x
  have k := h.const_sub (1:ℝ)
  have a := (k.pow 3).const_mul (u.a:ℝ)
  have b := (h.const_mul (3*(u.b:ℝ))).mul (k.pow 2)
  have c := ((h.pow 2).const_mul (3*(u.c:ℝ))).mul k
  have d := (h.pow 3).const_mul (u.d:ℝ)
  apply ((((a.add b).add c).add d).div_const 1000000000000).congr_deriv
  simp only [slope,Pi.pow_apply,Nat.reduceSub]
  ring

def lower (u : Cubic) (l : ℤ) : Bool :=
  decide (l ≤ u.a ∧ l ≤ u.b ∧ l ≤ u.c ∧ l ≤ u.d)

/-- The lower bound concerns the whole interval, including both endpoints. -/
theorem bound (u : Cubic) {l : ℤ} (hl : u.lower l = true)
    {x : ℝ} (hx : x ∈ Icc 0 1) : (l:ℝ) / 1000000000000 ≤ u.eval x := by
  unfold lower at hl
  obtain ⟨h₀,h₁,h₂,h₃⟩ := of_decide_eq_true hl
  have h : 0 ≤ x := hx.1
  have k : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  unfold eval
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [
    mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ u.a by exact_mod_cast h₀) (pow_nonneg k 3),
    mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ u.b by exact_mod_cast h₁)
      (mul_nonneg h (sq_nonneg (1-x))),
    mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ u.c by exact_mod_cast h₂)
      (mul_nonneg (sq_nonneg x) k),
    mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ u.d by exact_mod_cast h₃) (pow_nonneg h 3)]

end Cubic

/-- The angular piece traverses the Bernstein parameter from one to zero. -/
def pull (p : AngularPiece) (u : Cubic) (s : ℝ) : ℝ := u.eval (1-s/p.S)

private theorem pull_rate (p : AngularPiece) (u : Cubic) (s : ℝ) :
    HasDerivAt (p.pull u) (u.slope (1-s/p.S) * -(1/p.S)) s :=
  (u.eval_deriv _).comp s (((hasDerivAt_id' s).div_const p.S).const_sub (1:ℝ))

theorem pull_diff (p : AngularPiece) (u : Cubic) : Differentiable ℝ (p.pull u) :=
  fun s => (p.pull_rate u s).differentiableAt

theorem pull_deriv (p : AngularPiece) (u : Cubic) (s : ℝ) :
    p.S * deriv (p.pull u) s = -u.slope (1-s/p.S) := by
  rw [(p.pull_rate u s).deriv]
  field_simp [p.size.ne']

theorem pull_zero (p : AngularPiece) (u : Cubic) :
    p.pull u 0 = (u.d:ℝ)/1000000000000 := by
  rw [pull,zero_div,sub_zero,Cubic.eval_one]

theorem pull_end (p : AngularPiece) (u : Cubic) :
    p.pull u p.S = (u.a:ℝ)/1000000000000 := by
  rw [pull,div_self p.size.ne',sub_self,Cubic.eval_zero]

theorem pull_bound (p : AngularPiece) (u : Cubic) {l : ℤ} (hl : u.lower l = true)
    {s : ℝ} (hs : s ∈ Icc 0 p.S) : (l:ℝ)/1000000000000 ≤ p.pull u s :=
  u.bound hl ⟨sub_nonneg.mpr ((div_le_one p.size).mpr hs.2),
    sub_le_self _ (div_nonneg hs.1 p.size.le)⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Cubic.eval_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Cubic.bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.pull_diff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.pull_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.pull_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.pull_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.pull_bound


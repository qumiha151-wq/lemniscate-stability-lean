import Migration.Carrier.Macro.AdjointProducts

/-! # The transpose has the first derivative sign reversed, with no complex conjugation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

variable (F G H : Factor) (f : Field a b) (t : ℝ)

def block (x : ℝ) := mul2 F f t x + (-1:ℂ)*mul1 G f t x + mul0 H f t x

theorem block_cont : Continuous (block F G H f t) :=
  ((mul2_cont F f t).add (continuous_const.mul (mul1_cont G f t))).add (mul0_cont H f t)

theorem block_period : Cyclic (block F G H f t) := by
  intro x
  unfold block
  rw [cyclic_zero.mp (mul2_twist F f t) x,cyclic_zero.mp (mul1_twist G f t) x,
    cyclic_zero.mp (mul0_twist H f t) x]

theorem mul1_cf (n : ℤ) : cf 0 (mul1 F f t) n = diffSymbol n * cf 0 (mul0 F f t) n := by
  rw [cf_deriv (mul0_twist F f t) (mul0_d F f t) (mul1_cont F f t),diff_zero]

theorem mul2_cf (n : ℤ) : cf 0 (mul2 F f t) n = diffSymbol n ^ 2 * cf 0 (mul0 F f t) n := by
  rw [cf_deriv (mul1_twist F f t) (mul1_d F f t) (mul2_cont F f t),diff_zero,mul1_cf,sq,
    mul_assoc]

theorem block_cf (n : ℤ) :
    cf 0 (block F G H f t) n =
    diffSymbol (-n)^2 * cf 0 (mul0 F f t) n +
    diffSymbol (-n) * cf 0 (mul0 G f t) n + cf 0 (mul0 H f t) n := by
  have v : Continuous (fun x => (-1:ℂ) * mul1 G f t x) :=
    continuous_const.mul (mul1_cont G f t)
  have u : Continuous (fun x => mul2 F f t x + (-1:ℂ)*mul1 G f t x) :=
    (mul2_cont F f t).add v
  unfold block
  rw [cf_add 0 n u (mul0_cont ..),cf_add 0 n (mul2_cont ..) v,cf_const_mul,
    mul1_cf,mul2_cf,diff_neg]
  ring

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.block_cf

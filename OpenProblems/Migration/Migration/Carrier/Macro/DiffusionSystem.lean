import Migration.Carrier.Macro.SmoothFactor

/-! # The two spatial equations and the Fourier matrix before transposition -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

def sign (e : Bool) : ℝ := if e then -1 else 1

theorem sign_sq (e : Bool) : sign e ^ 2 = 1 := by cases e <;> norm_num [sign]

theorem sign_abs (e : Bool) : |sign e| = 1 := by cases e <;> norm_num [sign]

def diffSymbol (n : ℤ) := (n:ℂ)*Complex.I

theorem diff_zero (n : ℤ) : symbol 0 n * Complex.I = diffSymbol n := by
  simp [symbol,diffSymbol]

theorem diff_neg (n : ℤ) : diffSymbol (-n) = -diffSymbol n := by simp [diffSymbol]

theorem diff_bound (n : ℤ) : ‖diffSymbol n‖ ≤ wt n := by
  simp [diffSymbol,wt]

structure Law (a b d : ℝ) where
  c : ℝ × ℝ → ℝ
  rate : Rate c a b d
  B : Bool → Bool → Factor
  C : Bool → Bool → Factor

namespace Law
variable (D : Law a b d)

def leading (i j : Bool) : Factor where
  fn z := (if i=j then (sign j : ℂ) else 0) * (D.c z : ℂ)
  reg := ⟨contDiff_const.mul D.rate.coefficient_family.smooth,fun t x => by
    rw [D.rate.period]⟩

theorem leading_at (i j : Bool) (t x : ℝ) :
    (D.leading i j).atTime t x = if i=j then (sign j:ℂ) * D.c (t,x) else 0 := by
  simp [Factor.atTime,slice,leading,ite_mul]

def matrix (i j : Slot) : Paths a b :=
  diffSymbol j.2 ^ 2 • (D.leading i.1 j.1).coef a b (i.2-j.2) +
  diffSymbol j.2 • (D.B i.1 j.1).coef a b (i.2-j.2) +
    (D.C i.1 j.1).coef a b (i.2-j.2)

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.sign_sq
#print axioms MigrationGeometry.Carrier.Macro.Law.leading_at

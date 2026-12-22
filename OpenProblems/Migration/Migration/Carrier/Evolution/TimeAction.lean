import Migration.Carrier.Evolution.TimeMultiplier

/-! # Continuous path multipliers on either time scale -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Times (S : Scale a b E) where
  op : Paths a b → E →L[ℂ] E
  bound : ∀ f x, ‖op f x‖ ≤ ‖f‖ * ‖x‖
  out : ∀ f y, op f (S.out y) = S.out (f * y)
  into : ∀ f x, S.into (op f x) = timeMul f (S.into x)

def massTimes (a b : ℝ) : Times (massScale a b) where
  op := timeMul
  bound := timeProduct_norm
  out := timeMul_incl
  into _ _ := rfl

def supTimes (a b : ℝ) : Times (supScale a b) where
  op := ContinuousLinearMap.mul ℂ (Paths a b)
  bound := norm_mul_le
  out _ _ := rfl
  into f x := (timeMul_incl f x).symm

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.massTimes
#print axioms MigrationGeometry.Carrier.Evolution.supTimes

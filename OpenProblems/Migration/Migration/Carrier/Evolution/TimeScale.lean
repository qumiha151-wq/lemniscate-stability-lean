import Migration.Carrier.Evolution.SlowSuperposition

/-! # A common interface for integral and uniform estimates -/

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

/-- A time norm between continuous paths and integrable functions.  Each entry bound
in this norm uses the same kernel majorant as in the two concrete spaces. -/
structure Scale (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  into : E →L[ℂ] Data a b
  out : Paths a b →L[ℂ] E
  compat : ∀ y, into (out y) = incl a b y
  bound : ∀ {d ν R : ℝ} {T : Data a b →L[ℂ] Paths a b},
    TimeBounds d ν a b R T → ∀ x, d*|ν| * ‖out (T (into x))‖ ≤ R * ‖x‖

def massScale (a b : ℝ) : Scale a b (Data a b) where
  into := ContinuousLinearMap.id ℂ _
  out := incl a b
  compat _ := rfl
  bound h x := h.mass x

def supScale (a b : ℝ) : Scale a b (Paths a b) where
  into := incl a b
  out := ContinuousLinearMap.id ℂ _
  compat _ := rfl
  bound h x := h.uniform x

theorem Scale.input (S : Scale a b E) {x : ℤ → E} (s : OrderSum wt k x) :
    OrderSum wt k (S.into ∘ x) := by
  apply (s.mul_left ‖S.into‖).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (wt_pos n).le k) (norm_nonneg _))
  intro n
  rw [mul_left_comm ‖S.into‖]
  exact mul_le_mul_of_nonneg_left (S.into.le_opNorm _) (pow_nonneg (wt_pos n).le k)

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Scale.input
#print axioms MigrationGeometry.Carrier.Evolution.massScale
#print axioms MigrationGeometry.Carrier.Evolution.supScale

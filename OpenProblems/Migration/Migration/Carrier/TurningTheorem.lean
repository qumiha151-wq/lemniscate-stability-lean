import Migration.Carrier.SecantTurn

/-! # The turning tangent theorem for all regular simple closed C¹ plane curves -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {X : ℝ → ℂ} {x y h : ℝ}

/-- An integer rotation number, defined using a continuous lift of the
oriented velocity. Regularity is part of the assertion. -/
def Turns (X : ℝ → ℂ) (n : ℤ) :=
  (∀ x, deriv X x ≠ 0) ∧ ∃ φ : ℝ → ℝ, Continuous φ ∧
    (∀ x, (φ x : Angle) = (deriv X x).arg) ∧
    ∀ x, φ (x+2*π) = φ x + (n:ℝ)*(2*π)

theorem Turns.unique {m n : ℤ} (k : Turns X m) (l : Turns X n) : m = n := by
  obtain ⟨_,f,c,d,u⟩ := k
  obtain ⟨_,g,e,w,v⟩ := l
  have h (x : ℝ) : (f x : Angle) - (g x : Angle) = 0 := by rw [d,w,sub_self]
  have j := lift_difference c e h (0+2*π) 0
  rw [u,v] at j
  have a : (m:ℝ)*(2*π) = (n:ℝ)*(2*π) := by linarith
  exact_mod_cast (mul_right_cancel₀ period_pos.ne' a)

theorem turning (p : Embedded X) : Turns X 1 ∨ Turns X (-1) := by
  obtain ⟨A,k⟩ := secant_lift p
  obtain ⟨x,d⟩ := supporting_point p
  let φ := fun y => A (y,0)
  have c : Continuous φ := k.cont.comp (continuous_id.prodMk continuous_const)
  have e (y : ℝ) : (φ y : Angle) = (deriv X y).arg := by
    rw [← secant_zero]
    exact k.angle _ _ (left_mem_Icc.mpr period_pos.le)
  have z (y : ℝ) : φ (y+2*π) - φ y = 2*(A (x,2*π) - A (x,0)) := k.double p y x
  rcases k.support p d with r|r
  · left
    refine ⟨p.regular,φ,c,e,fun y => ?_⟩
    rw [Int.cast_one,one_mul]
    linarith [z y]
  right
  refine ⟨p.regular,φ,c,e,fun y => ?_⟩
  rw [Int.cast_neg,Int.cast_one]
  linarith [z y]

theorem unsigned {n : ℤ} (p : Embedded X) (k : Turns X n) : |n| = 1 := by
  rcases turning p with u|u
  · rw [k.unique u,abs_one]
  rw [k.unique u,abs_neg,abs_one]

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.Turns.unique
#print axioms MigrationGeometry.Carrier.Degree.turning
#print axioms MigrationGeometry.Carrier.Degree.unsigned

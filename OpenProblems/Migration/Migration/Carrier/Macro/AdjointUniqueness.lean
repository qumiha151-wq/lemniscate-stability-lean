import Migration.Carrier.Macro.RateReciprocal

/-! # Uniqueness for both time directions under one linear lower order bound -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b M T L d t : ℝ} {c : ℝ × ℝ → ℝ}

theorem linear_to_square {X Y K u v x z : ℝ}
    (p : 0 ≤ X) (q : 0 ≤ Y) (l : X+Y ≤ K*(u+v+x+z)) :
    X^2+Y^2 ≤ 4*K^2*(u^2+v^2+x^2+z^2) := by
  have w : (u+v+x+z)^2 ≤ 4*(u^2+v^2+x^2+z^2) := by
    linarith only [sq_nonneg (u-v),sq_nonneg (u-x),sq_nonneg (u-z),
      sq_nonneg (v-x),sq_nonneg (v-z),sq_nonneg (x-z)]
  have i := pow_le_pow_left₀ (add_nonneg p q) l 2
  rw [mul_pow] at i
  linarith only [i,mul_nonneg p q,mul_le_mul_of_nonneg_left w (sq_nonneg K)]

theorem adjoint_unique {f g : Field a b} {i j K : ℝ} (h : Rate c a b d)
    (u : i^2=1) (v : j^2=1)
    (l : ∀ t ∈ Ioo a b, ∀ r, ‖f.err i (Function.curry c) t r‖ +
      ‖g.err j (Function.curry c) t r‖ ≤
      K*(‖f.u t r‖+‖f.x t r‖+‖g.u t r‖+‖g.x t r‖))
    (ht : t ∈ Icc a b) (r : ℝ) : f.u t r = 0 ∧ g.u t r = 0 := by
  obtain ⟨T,L,⟨w⟩⟩ := reciprocal_exists h (show 0 ≤ 4*K^2 by positivity)
  exact free_ends w u v
    (fun t ht r => linear_to_square (norm_nonneg _) (norm_nonneg _) (l t ht r)) ht r

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.adjoint_unique

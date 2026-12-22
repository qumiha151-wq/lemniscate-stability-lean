import Migration.Carrier.Macro.FiniteInput

/-! # The full defect is approximable in the coefficient-sum operator norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

variable {T : Slot → Slot → E →L[ℂ] F} {P : DataSum E →L[ℂ] DataSum F}
  {R : ℝ} {p q : ℕ}

theorem Assembles.approx [CompleteSpace F] (e : Assembles P T)
    (h : EntryBound 1 0 T) (u : ∀ i j, Approximable (T i j)) : Approximable P := by
  obtain ⟨_,_,v⟩ := h.columns
  apply column_approximation
  · intro j
    have y : P.comp (put j) = ∑' i, lifted T j i := by
      apply ContinuousLinearMap.ext
      intro x
      apply data_ext
      intro i
      rw [ContinuousLinearMap.comp_apply,e i j x,lifted_apply (v j).1]
    rw [y]
    exact approximable_series (lifted_series (v j).1).hasSum
      (fun i => (u i j).push (put i))
  intro ε p
  filter_upwards [h.tail p] with j r x
  exact (e.bound j (v j).1 x).trans (mul_le_mul_of_nonneg_right r (norm_nonneg _))

variable {a b d : ℝ}

theorem Law.complete_remainder (D : Law a b d) (l : a ≤ b) :
    ∃ K, Assembles K (scaled (supScale a b) (D.remainder l)) ∧ Approximable K := by
  have h := D.remainder_gain l (supTimes a b)
  obtain ⟨K,v⟩ := h.assemble
  exact ⟨K,v,v.approx h (fun i j => D.remainder_approx l i j)⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Assembles.approx
#print axioms MigrationGeometry.Carrier.Macro.Law.complete_remainder

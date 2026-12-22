import Migration.Carrier.Macro.SmallColumns

/-! # Truncation in input modes costs the supremum of the discarded column norms -/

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

variable {T : Slot → E →L[ℂ] F} {R : ℝ}

variable {B : DataSum E →L[ℂ] F}

def finitely (B : DataSum E →L[ℂ] F) (s : Finset Slot) :=
  ∑ i ∈ s, (B.comp (put i)).comp (get i)

theorem finitely_apply (s : Finset Slot) (j : Slot) (x : E) :
    finitely B s (put j x) = if j ∈ s then B (put j x) else 0 := by
  rw [finitely,sum_apply]
  simp only [ContinuousLinearMap.comp_apply,get_put]
  by_cases p : j ∈ s
  · rw [Finset.sum_eq_single_of_mem j p,if_pos p,if_pos rfl]
    intro i _ n
    simp [n]
  rw [if_neg p]
  apply Finset.sum_eq_zero
  intro i h
  have n : i ≠ j := fun e => p (e ▸ h)
  simp [n]

theorem column_approximation (p : ∀ i, Approximable (B.comp (put i)))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ x, ‖B (put i x)‖ ≤ ε*‖x‖) :
    Approximable B := by
  classical
  apply by_precision
  intro ε q
  have u := eventually_cofinite.mp (h ε q)
  refine ⟨finitely B u.toFinset,approximable_sum _ (fun i => (p i).pull (get i)),?_⟩
  apply column_norm_bound q.le
  intro i x
  rw [sub_apply,finitely_apply]
  split
  · rw [sub_self,norm_zero]
    exact mul_nonneg q.le (norm_nonneg _)
  next v =>
    rw [sub_zero]
    simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at v
    exact v x

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.column_approximation

import Migration.Carrier.Evolution.MixedGain

/-! # Pass estimates on spectral columns back to the original ordering -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {I J E : Type*} [NormedAddCommGroup E] {u : I → ℝ} {v : J → ℝ}
  {j k : ℕ} {x : I → J → E}
variable {F : Type*} [NormedAddCommGroup F] {y : I → J → F} {r : ℕ} {C : ℝ}

theorem Mixed.columns (s : Mixed u j v k x) (p : ∀ i, 0 < u i) (q : ∀ l, 0 < v l)
    (h : ∀ l, OrderSum u j (Function.swap x l) →
      OrderSum u j (Function.swap y l) ∧
      v l ^ r * orderNorm u j (Function.swap y l) ≤ C * orderNorm u j (Function.swap x l)) :
    Mixed u j v (k+r) y ∧ mixedNorm u j v (k+r) y ≤ C * mixedNorm u j v k x := by
  obtain ⟨e,t⟩ := (s.flip p q).gain (fun l => (q l).le) (fun i => (p i).le) h
  rw [s.flip_norm p q,← e.flip_norm q p] at t
  exact ⟨e.flip q p,t⟩

theorem Mixed.column_bound (s : Mixed u j v k x) (p : ∀ i, 0 < u i) (q : ∀ l, 0 < v l)
    (h : ∀ l, OrderSum u j (Function.swap x l) →
      OrderSum u j (Function.swap y l) ∧
      orderNorm u j (Function.swap y l) ≤ C * orderNorm u j (Function.swap x l)) :
    Mixed u j v k y ∧ mixedNorm u j v k y ≤ C * mixedNorm u j v k x := by
  apply s.columns (r := 0) p q
  intro l e
  simpa only [pow_zero,one_mul] using h l e

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Mixed.columns
#print axioms MigrationGeometry.Carrier.Evolution.Mixed.column_bound

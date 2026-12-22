import Migration.Carrier.Evolution.ChannelSeries

/-! # Record a common majorant and the gain for a single spectral value -/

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
variable [CompleteSpace E] {x : ℤ → E} {δ : ℝ}
namespace Rate
variable {h : Rate c A B d} {g : Clock A B a b σ} (S : Scale a b E)
  {ν : ℝ}

structure Bounds (h : Rate c A B d) (g : Clock A B a b σ) (ν : ℝ) (k : ℕ)
    (M : ℤ → ℝ) : Prop where
  major : Majorant k M
  both : ∀ n, TimeBounds d ν a b (M n) (h.entry g ν n) ∧
              TimeBounds d ν a b (M n) (h.productEntry g ν n)

theorem all_bounds (h : Rate c A B d) (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ {a b σ}, ∀ g : Clock A B a b σ, ∀ ν, Bounds h g ν k M := by
  obtain ⟨M,p,s⟩ := h.common k
  exact ⟨M,p,fun g ν => ⟨p,s g ν⟩⟩

theorem Bounds.fourth (bnd : Bounds h g ν k M)
    (p : 0 < δ) (v : δ ≤ |ν|) (s : OrderSum wt k x) :
    OrderSum wt k (h.value g S ν x) ∧
      eig ν ^ 4 * orderNorm wt k (h.value g S ν x) ≤
      cost4 d δ * mom M k * orderNorm wt k x := by
  rw [h.value_eq g S ν s]
  have r := pow_pos (zero_lt_one.trans_le (eig_one ν)) 4
  exact (combine_gain bnd.major (zero_le_one.trans (cost4_one h.pos p)) r s
    (fun n z => S.out (h.entry g ν n (S.into z))) (fun n z =>
      gain_fourth_le h.pos p v (norm_nonneg _) (S.bound (bnd.both n).1 z))).2

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.Bounds.fourth
#print axioms MigrationGeometry.Carrier.Evolution.Rate.all_bounds

import Migration.Carrier.LongPeriod.FastIndex

/-! # Moving the phase by the exact slow wavenumber gives the physical differential operator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
  {E : Type*} [NormedAddCommGroup E] {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E] [CompleteSpace E]

def physical (N : ℤ) (f : ℤ → E) (q : ℤ) :=
  ∑' t, row (waveNo N q) t • f (q-N*t)

def moved (N r : ℤ) (x : ℤ → ℤ → E) (m : ℤ) :=
  Frozen.jacobi (waveNo N r + waveNo N m) (x m)

def summand (N r q : ℤ) (x : ℤ → ℤ → E) (l t : ℤ) :=
  row (waveNo N q) t • x (slow N r q l) (l-t)

theorem summand_sum (p : 0 < N) (r q : ℤ) (s : Mixed wt k wt j x) :
    Summable (Function.uncurry (summand N r q x)) := by
  let C := ∑' t, ‖row (waveNo N q) t‖
  apply Summable.of_norm_bounded ((fast_sum p r q s).mul_left C)
  rintro ⟨l,t⟩
  rw [Function.uncurry_apply_pair,summand,norm_smul]
  exact mul_le_mul_of_nonneg_right
    ((row_total _).le_tsum t (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem summand_fast (p : 0 < N) (r q l : ℤ) (s : Mixed wt k wt j x) :
    HasSum (summand N r q x l) (moved N r x (slow N r q l) l) := by
  apply (cell_row_sum (s.row _) _ l).congr_fun
  intro t
  unfold summand
  rw [← physical_slow p]

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.summand_sum
#print axioms MigrationGeometry.Carrier.LongPeriod.summand_fast

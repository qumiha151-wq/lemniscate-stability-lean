import Migration.Carrier.Evolution.ChannelAgreement

/-! # Two weighted indices with independent orders and Banach coefficients -/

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

structure Mixed (u : I → ℝ) (j : ℕ) (v : J → ℝ) (k : ℕ) (x : I → J → E) : Prop where
  row : ∀ i, OrderSum v k (x i)
  total : Summable (fun i => u i ^ j * orderNorm v k (x i))

def mixedNorm (u : I → ℝ) (j : ℕ) (v : J → ℝ) (k : ℕ) (x : I → J → E) :=
  ∑' i, u i ^ j * orderNorm v k (x i)

theorem mixed_nn (p : ∀ i, 0 ≤ u i) (q : ∀ l, 0 ≤ v l) (j k : ℕ) (x : I → J → E) :
    0 ≤ mixedNorm u j v k x :=
  tsum_nonneg fun i => mul_nonneg (pow_nonneg (p i) _) (norm_nn q _ _)

theorem mixed_iff (p : ∀ i, 0 < u i) (q : ∀ l, 0 < v l) :
    Mixed u j v k x ↔
    Summable (fun t : I × J => u t.1 ^ j * (v t.2 ^ k * ‖x t.1 t.2‖)) := by
  rw [summable_prod_of_nonneg (fun t => mul_nonneg (pow_pos (p _) _).le
    (mul_nonneg (pow_pos (q _) _).le (norm_nonneg _)))]
  simp_rw [tsum_mul_left]
  constructor
  · exact fun h => ⟨fun i => (h.row i).mul_left _,h.total⟩
  exact fun h => ⟨fun i => (summable_mul_left_iff (pow_ne_zero j (p i).ne')).mp
    (h.1 i),h.2⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.mixed_nn
#print axioms MigrationGeometry.Carrier.Evolution.mixed_iff

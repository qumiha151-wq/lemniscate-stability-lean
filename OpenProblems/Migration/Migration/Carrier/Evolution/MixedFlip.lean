import Migration.Carrier.Evolution.MixedSums

/-! # Interchange spectral and slow indices without changing the norm -/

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

theorem Mixed.flip (s : Mixed u j v k x) (p : ∀ i, 0 < u i) (q : ∀ l, 0 < v l) :
    Mixed v k u j (Function.swap x) := by
  apply (mixed_iff q p).mpr
  apply ((mixed_iff p q).mp s).prod_symm.congr
  intro t
  exact mul_left_comm ..

theorem Mixed.flip_norm (s : Mixed u j v k x) (p : ∀ i, 0 < u i) (q : ∀ l, 0 < v l) :
    mixedNorm v k u j (Function.swap x) = mixedNorm u j v k x := by
  have r : Summable (Function.uncurry (fun i l => u i ^ j * (v l ^ k * ‖x i l‖))) :=
    (mixed_iff p q).mp s
  unfold mixedNorm orderNorm
  simp_rw [← tsum_mul_left]
  refine Eq.trans ?_ r.tsum_comm
  exact tsum_congr fun l => tsum_congr fun i => mul_left_comm ..

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Mixed.flip
#print axioms MigrationGeometry.Carrier.Evolution.Mixed.flip_norm

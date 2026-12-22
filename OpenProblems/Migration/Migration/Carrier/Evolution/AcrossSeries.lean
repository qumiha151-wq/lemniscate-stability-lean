import Migration.Carrier.Evolution.AbsoluteMixed

/-! # Commute a bounded change of coordinate with a series of slow operators -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x : ℤ → I → E} {n : ℤ}

theorem across_series {r : I → ℂ} (a : ∀ i, ‖r i‖ ≤ 1)
    {P : ℤ → E →L[ℂ] E} {C : ℝ} (b : ∀ m z, ‖P m z‖ ≤ C * ‖z‖)
    (s : Summable (fun t : ℤ × I => ‖x t.1 t.2‖))
    {f : I → E} {w : ℤ → E} {z : E}
    (u : ∀ i, HasSum (fun m => P m (x (n-m) i)) (f i))
    (v : ∀ j, HasSum (fun i => r i • x j i) (w j))
    (d : HasSum (fun i => r i • f i) z) :
    HasSum (fun m => P m (w (n-m))) z := by
  apply swap_series (p := fun i m => r i • P m (x (n-m) i)) _
    (fun i => (u i).const_smul _) _ d
  · apply Summable.of_norm_bounded ((shifted_absolute s n).mul_left C)
    rintro ⟨i,m⟩
    rw [Function.uncurry_apply_pair,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a i)).trans (b _ _)
  intro m
  apply ((P m).hasSum (v (n-m))).congr_fun
  exact fun i => (map_smul (P m) _ _).symm

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.across_series

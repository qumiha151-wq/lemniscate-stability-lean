import Migration.Carrier.Evolution.SpectralFamily

/-! # Continuity and trace control independent of the length of the interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ δ : ℝ} {c : ℝ × ℝ → ℝ} {j k : ℕ} {M : ℤ → ℝ}
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : I → ℝ} {x : ℤ → I → E}
namespace Rate
variable {h : Rate c A B d} {g : Clock A B a b σ} (S : Scale a b E)
  {w : I → ℝ}

structure Family (h : Rate c A B d) (g : Clock A B a b σ) (μ : I → ℝ)
    (k : ℕ) (M : ℤ → ℝ) : Prop where
  major : Majorant k M
  bounds : ∀ i, Bounds h g (μ i) k M

theorem uniform (h : Rate c A B d) (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ {a b σ}, ∀ g : Clock A B a b σ, ∀ μ : I → ℝ,
      Family h g μ k M := by
  obtain ⟨M,p,l⟩ := h.all_bounds k
  exact ⟨M,p,fun g μ => ⟨p,fun _ => l g _⟩⟩

theorem Family.path (l : Family h g μ k M)
    {f : ℤ → I → Data a b} (q : ∀ i, 0 < w i) (s : Mixed wt k w j f) :
    Mixed wt k w j (h.traj g (massScale a b) μ f) ∧
    mixedNorm wt k w j (h.traj g (massScale a b) μ f) ≤ mom M k * mixedNorm wt k w j f :=
  s.column_bound wt_pos q (fun i r => (l.bounds i).trace r)

theorem Family.cont (l : Family h g μ k M)
    (q : ∀ i, 0 < w i) (s : Mixed wt k w j x) :
    Mixed wt k w j (h.traj g S μ x) := by
  have r : Mixed wt k w j (fun n => S.into ∘ x n) := by
    apply (s.bound (y := fun n => S.into ∘ x n) (C := ‖S.into‖)
      (fun n => (wt_pos n).le) (fun i => (q i).le) _).1
    intro n e
    have b (i) : w i ^ j * ‖S.into (x n i)‖ ≤ ‖S.into‖ * (w i ^ j * ‖x n i‖) := by
      rw [mul_left_comm ‖S.into‖]
      exact mul_le_mul_of_nonneg_left (S.into.le_opNorm _) (pow_pos (q i) _).le
    have a := e.hasSum.mul_left ‖S.into‖
    have t := a.summable.of_nonneg_of_le (fun i =>
      mul_nonneg (pow_pos (q i) _).le (norm_nonneg _)) b
    exact ⟨t,hasSum_le b t.hasSum a⟩
  exact (l.path q r).1

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.Family.path
#print axioms MigrationGeometry.Carrier.Evolution.Rate.Family.cont
#print axioms MigrationGeometry.Carrier.Evolution.Rate.uniform

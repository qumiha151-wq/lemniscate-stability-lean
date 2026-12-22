import Migration.Carrier.Evolution.SwapSeries

/-! # The integrated equation with the actual variable coefficient after summing all slow frequencies -/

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
variable {x : ℤ → Data a b} {y : ℤ → Paths a b} {δ : ℝ}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ)

theorem solve_product (ν : ℝ) (s : OrderSum wt k x) (n : ℤ) :
    HasSum (fun m => h.multiplier g m * h.solve g ν x (n-m)) (h.product g ν x n) := by
  let f (i m : ℤ) := h.multiplier g m * h.entry g ν (n-i-m) (x i)
  obtain ⟨r,j,_⟩ := h.responses g ν s
  apply swap_series (p := f) _ (fun i => h.product_series g ν (n-i) (x i)) _ (j n)
  swap
  · intro m
    apply ((r (n-m)).mul_left _).congr_fun
    intro i
    unfold f
    rw [sub_right_comm]
  obtain ⟨M,l,u⟩ := h.common 0
  let D := ∑' i, M i
  have w : 0 ≤ D := tsum_nonneg l.nn
  have t := (h.multiplier_sum g).mul_right D
  apply Summable.of_norm_bounded ((order_total s).mul_of_nonneg t (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) w))
  rintro ⟨i,m⟩
  change ‖f i m‖ ≤ ‖x i‖ * (‖h.multiplier g m‖ * D)
  rw [mul_comm,mul_assoc]
  apply (norm_mul_le ..).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have e : M (n-i-m) ≤ D := l.total.le_tsum _ fun k _ => l.nn k
  exact ((u g ν (n-i-m)).1.point _).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

theorem superposition (ν : ℝ) (s : OrderSum wt k x) :
    OrderSum wt k (h.solve g ν x) ∧
    ∀ n, h.solve g ν x n ⟨start ν a b,start_in ν g.le⟩ = 0 ∧
      Evolves (h.solve g ν x n) (x n - (ν:ℂ) • incl a b
        (∑' m, h.multiplier g m * h.solve g ν x (n-m))) := by
  refine ⟨(h.responses g ν s).2.2.1,fun n => ⟨h.solve_zero g ν s n,?_⟩⟩
  rw [(h.solve_product g ν s n).tsum_eq]
  exact h.solve_evolves g ν s n

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.solve_product
#print axioms MigrationGeometry.Carrier.Evolution.Rate.superposition

import Migration.Carrier.Evolution.TimeScale

/-! # The same channel solution with both time derivatives recorded in their own spaces -/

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
variable {x : ℤ → E} {δ : ℝ}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ) (S : Scale a b E)

def path (ν : ℝ) (x : ℤ → E) := h.solve g ν (S.into ∘ x)

def value (ν : ℝ) (x : ℤ → E) := S.out ∘ h.path g S ν x

def drag (ν : ℝ) (x : ℤ → E) (n : ℤ) :=
  (ν:ℂ) • S.out (h.product g ν (S.into ∘ x) n)

def velocity (ν : ℝ) (x : ℤ → E) (n : ℤ) := x n - h.drag g S ν x n

theorem channel (ν : ℝ) (s : OrderSum wt k x) (n : ℤ) :
    Evolves (h.path g S ν x n) (S.into (h.velocity g S ν x n)) ∧
    HasSum (fun m => h.multiplier g m * h.path g S ν x (n-m))
      (h.product g ν (S.into ∘ x) n) ∧
    h.path g S ν x n ⟨start ν a b,start_in ν g.le⟩ = 0 := by
  have e := S.input s
  refine ⟨?_,h.solve_product g ν e n,h.solve_zero g ν e n⟩
  rw [velocity,drag,map_sub,map_smul,S.compat]
  exact h.solve_evolves g ν e n

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.channel

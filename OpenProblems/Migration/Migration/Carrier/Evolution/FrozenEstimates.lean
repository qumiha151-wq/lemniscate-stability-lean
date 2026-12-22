import Migration.Carrier.Evolution.FrozenBoundary

/-! # A single statement of the frozen problem on a time scale and the uniform estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ} (D : JacobiBasis ξ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a b : ℝ} {S : Scale a b E}
variable [CompleteSpace E]
variable {A B d σ δ : ℝ} {c : ℝ × ℝ → ℝ} {M : ℤ → ℝ}
  {h : Rate c A B d} (g : Clock A B a b σ) (R : Scale a b E)
  {ρ : ℝ} {f : ℤ → ℤ → E}

structure Result (D : JacobiBasis ξ) (h : Rate c A B d) (g : Clock A B a b σ)
    {S : Scale a b E} (T : Times S) (k j : ℕ) (C : ℝ) (f : ℤ → ℤ → E) : Prop where
  solves : Equation h g T ξ (project D f) (solution D h g S f) (derivative D h g S f)
  ends : Boundary D (solution D h g S f) g.le
  projected : project D (solution D h g S f) = solution D h g S f
  temporal : Mixed wt k wt j (derivative D h g S f)
  spatial : Mixed wt k wt (j+4) (pathValue S (solution D h g S f))
  bound : mixedNorm wt k wt j (derivative D h g S f) +
    mixedNorm wt k wt (j+4) (pathValue S (solution D h g S f)) ≤ C * mixedNorm wt k wt j f

theorem Constants.estimate (K : Constants h ρ k) (T : Times S) (r : 0 < ρ)
    (p : |ξ| ≤ 1) (α : Allowed ρ ξ) (s : Mixed wt k wt j f) :
    Result D h g T k j (K.first j + K.fourth j) f := by
  obtain ⟨l,e⟩ := boundary D h g S p s
  obtain ⟨t,u⟩ := K.time D g S p s
  obtain ⟨v,w⟩ := K.space D g S p α s
  refine ⟨solves D h g T p r α s,l,e,t,v,?_⟩
  rw [add_mul]
  exact add_le_add u w

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.Constants.estimate

import Migration.Carrier.Evolution.FrozenEstimates

/-! # One linear right inverse on the two time spaces with the additional integral-to-trace bound -/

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

def Linear (D : JacobiBasis ξ) (h : Rate c A B d) (g : Clock A B a b σ)
    (R : Scale a b E) (k j : ℕ) :=
  ∀ {f v : ℤ → ℤ → E}, Mixed wt k wt j f → Mixed wt k wt j v → ∀ z : ℂ,
    solution D h g R (z • f + v) = z • solution D h g R f + solution D h g R v ∧
    derivative D h g R (z • f + v) = z • derivative D h g R f + derivative D h g R v

structure Joint (D : JacobiBasis ξ) (h : Rate c A B d) (g : Clock A B a b σ)
    (k j : ℕ) (C H : ℝ) : Prop where
  integral : ∀ {f : ℤ → ℤ → Data a b}, Mixed wt k wt j f →
    Result D h g (massTimes a b) k j C f ∧
    Mixed wt k wt j (solution D h g (massScale a b) f) ∧
    mixedNorm wt k wt j (solution D h g (massScale a b) f) ≤ H * mixedNorm wt k wt j f
  uniform : ∀ {f : ℤ → ℤ → Paths a b}, Mixed wt k wt j f →
    Result D h g (supTimes a b) k j C f
  common : ∀ {f : ℤ → ℤ → Paths a b}, Mixed wt k wt j f →
    solution D h g (supScale a b) f =
      solution D h g (massScale a b) (fun n => incl a b ∘ f n) ∧
    (fun n => incl a b ∘ derivative D h g (supScale a b) f n) =
      derivative D h g (massScale a b) (fun n => incl a b ∘ f n)
  linear₁ : Linear D h g (massScale a b) k j
  linear₂ : Linear D h g (supScale a b) k j

theorem Constants.joint (K : Constants h ρ k) (r : 0 < ρ) (p : |ξ| ≤ 1)
    (α : Allowed ρ ξ) (j : ℕ) : Joint D h g k j (K.first j + K.fourth j) (K.trace j) where
  integral s := ⟨K.estimate D g _ r p α s,K.integral D g p s⟩
  uniform s := K.estimate D g _ r p α s
  common s := continuous_agreement D h g p s
  linear₁ s t z := linear D h g _ p s t z
  linear₂ s t z := linear D h g _ p s t z

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.Constants.joint

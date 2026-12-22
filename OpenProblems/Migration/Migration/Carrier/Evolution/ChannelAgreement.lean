import Migration.Carrier.Evolution.ChannelLinear

/-! # Compatibility of the solution and time derivative in the two time norms -/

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

theorem agreement (ν : ℝ) (x : ℤ → E) :
    h.path g S ν x = h.path g (massScale a b) ν (S.into ∘ x) ∧
    S.into ∘ h.value g S ν x = h.value g (massScale a b) ν (S.into ∘ x) ∧
    S.into ∘ h.velocity g S ν x = h.velocity g (massScale a b) ν (S.into ∘ x) := by
  refine ⟨rfl,funext (fun _ => S.compat _),?_⟩
  funext n
  rw [Function.comp_apply,velocity,drag,map_sub,map_smul,S.compat]
  rfl

theorem continuous_agreement (ν : ℝ) (y : ℤ → Paths a b) :
    h.path g (supScale a b) ν y = h.path g (massScale a b) ν (incl a b ∘ y) ∧
    incl a b ∘ h.velocity g (supScale a b) ν y =
      h.velocity g (massScale a b) ν (incl a b ∘ y) :=
  ⟨rfl,(h.agreement g (supScale a b) ν y).2.2⟩

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.agreement
#print axioms MigrationGeometry.Carrier.Evolution.Rate.continuous_agreement

import Migration.Carrier.Evolution.FrozenLinear

/-! # The inverse on continuous data is the restriction of the one on integrable coefficients -/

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
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
  {ρ : ℝ} {f : ℤ → ℤ → E}

theorem agreement (R : Scale a b E) (p : |ξ| ≤ 1) (s : Mixed wt k wt j f) :
    solution D h g R f =
      solution D h g (massScale a b) (fun n => R.into ∘ f n) ∧
    (fun n => R.into ∘ derivative D h g R f n) =
      derivative D h g (massScale a b) (fun n => R.into ∘ f n) := by
  obtain ⟨_,_,u⟩ := h.uniform (I := D.I) k
  have a := (resolve_bound D p s).1
  have t := ((u g D.μ).speed R (fun i => eig_pos (D.μ i)) a).1
  obtain ⟨v,w⟩ := h.family_agrees g R D.μ (resolve D f)
  unfold solution derivative
  rw [resolve_map D p s R.into,← v,← w]
  exact ⟨rfl,funext fun n => funext fun l => restore_map D p t R.into n l⟩

theorem continuous_agreement (p : |ξ| ≤ 1) {f : ℤ → ℤ → Paths a b} (s : Mixed wt k wt j f) :
    solution D h g (supScale a b) f =
      solution D h g (massScale a b) (fun n => incl a b ∘ f n) ∧
    (fun n => incl a b ∘ derivative D h g (supScale a b) f n) =
      derivative D h g (massScale a b) (fun n => incl a b ∘ f n) :=
  agreement D h g (supScale a b) p s

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.agreement
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.continuous_agreement

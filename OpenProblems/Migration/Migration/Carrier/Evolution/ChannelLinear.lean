import Migration.Carrier.Evolution.ChannelEstimates

/-! # The time solution and its derivative preserve superpositions -/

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

theorem linear (ν : ℝ) {y : ℤ → E} (s : OrderSum wt k x) (t : OrderSum wt k y) (z : ℂ) :
    h.path g S ν (z • x + y) = z • h.path g S ν x + h.path g S ν y ∧
    h.velocity g S ν (z • x + y) = z • h.velocity g S ν x + h.velocity g S ν y := by
  obtain ⟨r,p,_⟩ := h.responses g ν (S.input s)
  obtain ⟨u,q,_⟩ := h.responses g ν (S.input t)
  constructor
  · funext n
    apply HasSum.tsum_eq
    apply (((r n).const_smul z).add (u n)).congr_fun
    intro i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  · funext n
    have w : h.product g ν (S.into ∘ (z • x + y)) n =
        z • h.product g ν (S.into ∘ x) n + h.product g ν (S.into ∘ y) n := by
      apply HasSum.tsum_eq
      apply (((p n).const_smul z).add (q n)).congr_fun
      intro i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
    simp only [Pi.add_apply,Pi.smul_apply,velocity,drag,w,map_add,map_smul,
      smul_sub,smul_add,smul_comm (ν:ℂ) z,add_sub_add_comm]

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.linear

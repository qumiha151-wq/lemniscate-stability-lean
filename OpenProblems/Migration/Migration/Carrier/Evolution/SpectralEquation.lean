import Migration.Carrier.Evolution.TimeAction

/-! # The coefficientwise spectral equation with the actual product of the rate and the operator -/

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
variable (h : Rate c A B d) (g : Clock A B a b σ) {S : Scale a b E} (T : Times S)

theorem convolution (s : Mixed wt k (eig ∘ μ) j x) (n : ℤ) (i : I) :
    HasSum (fun m => T.op (h.multiplier g m) (action μ (h.amplitude g S μ x) (n-m) i))
      (x n i - h.speed g S μ x n i) := by
  obtain ⟨_,r,_⟩ := h.evolution g S s n i
  have e := (S.out.hasSum r).const_smul (μ i : ℂ)
  change HasSum _
    (x n i - (x n i - h.drag g S (μ i) (Function.swap x i) n))
  rw [sub_sub_cancel]
  apply e.congr_fun
  intro m
  rw [action,amplitude,map_smul,T.out]

theorem spectral_equation (s : Mixed wt k (eig ∘ μ) j x) (n : ℤ) (i : I) :
    Evolves (h.traj g S μ x n i) (S.into (h.speed g S μ x n i)) ∧
      h.speed g S μ x n i +
        (∑' m, T.op (h.multiplier g m) (action μ (h.amplitude g S μ x) (n-m) i)) = x n i ∧
      h.traj g S μ x n i ⟨start (μ i) a b,start_in (μ i) g.le⟩ = 0 := by
  obtain ⟨p,_,r⟩ := h.evolution g S s n i
  rw [(h.convolution g T s n i).tsum_eq,add_sub_cancel]
  exact ⟨p,rfl,r⟩

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.convolution
#print axioms MigrationGeometry.Carrier.Evolution.Rate.spectral_equation

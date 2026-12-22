import Migration.Carrier.Evolution.CellCosts

/-! # Uniform data chosen before the time interval, the Bloch phase and the basis -/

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

structure Constants (h : Rate c A B d) (ρ : ℝ) (k : ℕ) where
  δ : ℝ
  positive : 0 < δ
  gap : Gap ρ δ
  M : ℤ → ℝ
  major : Majorant k M
  bounds : ∀ {a b σ}, ∀ g : Clock A B a b σ, ∀ ν, Rate.Bounds h g ν k M

theorem constants (h : Rate c A B d) (r : 0 < ρ) (k : ℕ) :
    Nonempty (Constants h ρ k) := by
  obtain ⟨δ,p,v⟩ := gap_exists r
  obtain ⟨M,q,u⟩ := h.all_bounds k
  exact ⟨δ,p,v,M,q,u⟩

namespace Constants
variable (K : Constants h ρ k)

def trace (j : ℕ) := through j j (mom K.M k)
def first (j : ℕ) := through j j (1 + d⁻¹ * mom K.M k)
def fourth (j : ℕ) := through j (j+4) (cost4 d K.δ * mom K.M k)

theorem family : Rate.Family h g D.μ k K.M :=
  ⟨K.major,fun _ => K.bounds g _⟩

theorem nonneg (j : ℕ) : 0 ≤ K.trace j ∧ 0 ≤ K.first j ∧ 0 ≤ K.fourth j := by
  have t := K.major.nonneg
  have l := h.pos
  exact ⟨through_nn _ _ t,through_nn _ _ (by positivity),
    through_nn _ _ (mul_nonneg (zero_le_one.trans (cost4_one l K.positive)) t)⟩

end Constants
end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.constants
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.Constants.nonneg
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.Constants.family

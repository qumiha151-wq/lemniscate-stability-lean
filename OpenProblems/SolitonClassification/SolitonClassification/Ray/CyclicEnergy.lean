import SolitonClassification.Ray.ScaledJet

/-! # Growing and decaying quadratic energies for a three-cycle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Jet

variable (z : Jet)

def u := z.a + z.b + z.c
def A := z.u^2
def Z := (z.a-z.b)^2 + (z.b-z.c)^2 + (z.c-z.a)^2
def E := z.A + z.Z
def W := z.E + z.d^2

theorem A0 : 0 ≤ z.A := sq_nonneg _
theorem Z0 : 0 ≤ z.Z := by unfold Z; positivity
theorem E0 : 0 ≤ z.E := add_nonneg z.A0 z.Z0
theorem AE : z.A ≤ z.E := le_add_of_nonneg_right z.Z0
theorem ZE : z.Z ≤ z.E := le_add_of_nonneg_left z.A0
theorem EW : z.E ≤ z.W := le_add_of_nonneg_right (sq_nonneg _)

theorem split : z.E = 3*(z.a^2+z.b^2+z.c^2) := by
  unfold E A Z u
  ring

theorem parts : z.a^2 ≤ z.E ∧ z.b^2 ≤ z.E ∧ z.c^2 ≤ z.E := by
  rw [z.split]
  constructor
  · linarith [sq_nonneg z.a,sq_nonneg z.b,sq_nonneg z.c]
  constructor <;> linarith [sq_nonneg z.a,sq_nonneg z.b,sq_nonneg z.c]

theorem deviations : (3*z.a-z.u)^2 ≤ 2*z.Z ∧ (3*z.b-z.u)^2 ≤ 2*z.Z ∧
    (3*z.c-z.u)^2 ≤ 2*z.Z := by
  unfold Z u
  refine ⟨?_,?_,?_⟩
  · linarith only [sq_nonneg (z.b-z.c)]
  · linarith only [sq_nonneg (z.c-z.a)]
  · linarith only [sq_nonneg (z.a-z.b)]

def perturb (δ : ℝ) := z.e δ + z.f δ + z.g δ
def growth (δ : ℝ) := 2*z.A + 2*z.u*z.perturb δ
def decay (δ : ℝ) := -z.Z + 2*((3*z.a-z.u)*z.e δ +
  (3*z.b-z.u)*z.f δ + (3*z.c-z.u)*z.g δ)
def drift (δ : ℝ) := 2*z.d*z.h δ

end Jet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.split
#print axioms ClosedSimilarity.Limits.Ray.Jet.deviations

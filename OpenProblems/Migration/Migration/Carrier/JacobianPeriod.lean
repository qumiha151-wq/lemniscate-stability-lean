import Migration.Carrier.TrackFields

/-! # Both phases act periodically on the full linear map -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

theorem jac_period (x : ℝ) : jac (x+2*π) = jac x := by
  have h : law (x+2*π) = law x := by
    funext y
    simp only [law,transverse,rest,T_period x,k_period x]
  exact congrArg (fderiv ℝ) h

def jacDelta (Y : ℝ → ℝ → ℂ) (p : CellPoint) :=
  jac p.2.1 (expanded Y p) - jac p.2.1 (reference Y p)

theorem Cyclic.jacDelta (r : Cyclic Y) (e : ℝ) :
    Repeats (fun q => Modulation.jacDelta Y (e,q)) := by
  constructor
  · intro t a x
    simp only [Modulation.jacDelta,expanded,reference,sample_fast Y e t a x,jac_period x]
  · intro x t a
    simp only [Modulation.jacDelta,expanded,reference,r.sample_slow e x t a]

structure Coefficient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : Set ℝ) (δ : ℝ) (R : CellPoint → F) : Prop where
  smooth : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ R p
  jets : BoundedJets (slab J δ) R
  fast : ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ t ∈ J, ∀ a,
    Function.Periodic (fun x => R (e,x,t,a)) (2*π)
  slow : ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ t ∈ J, ∀ x,
    Function.Periodic (fun a => R (e,x,t,a)) (2*π)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.jac_period
#print axioms MigrationGeometry.Carrier.Modulation.Cyclic.jacDelta

import Migration.Carrier.Frequency.JacobiEquivalence
import Migration.Carrier.SpectralGap

/-! # Every nonzero periodic eigenvalue automatically removes both translations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {V W : Jet} {ξ μ : ℝ}

theorem eigen_moment (g : ℝ → ℝ) (d : μ ≠ 0) (h : ∀ x, V.J x = μ*V.v x)
    (a : moment g V.J = 0) : moment g V.v = 0 := by
  apply (mul_eq_zero.mp (show μ * moment g V.v = 0 from ?_)).resolve_left d
  rw [moment,← prim_scale,← a,moment]
  congr 1
  funext x
  rw [h,mul_left_comm]

theorem eigen_centered (d : μ ≠ 0) (h : ∀ x, V.J x = μ*V.v x)
    (q : Function.Periodic V.v (2*π)) : V.Centered := by
  have a := V.balanced q
  exact ⟨q,eigen_moment _ d h a.1,eigen_moment _ d h a.2⟩

theorem jet_constrained (d : μ ≠ 0) (q : Quasi (phase 0) (Jet.value V W))
    (e : ∀ x, Jet.image V W x = μ * Jet.value V W x) : V.Centered ∧ W.Centered := by
  have a : Function.Periodic (Jet.value V W) (2*π) := cyclic_zero.mp q
  constructor
  · apply eigen_centered d
    · intro x
      simpa [Jet.image,Jet.value,pairC] using congrArg Complex.re (e x)
    exact fun x => congrArg Complex.re (a x)
  · apply eigen_centered d
    · intro x
      simpa [Jet.image,Jet.value,pairC] using congrArg Complex.im (e x)
    exact fun x => congrArg Complex.im (a x)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.eigen_centered
#print axioms MigrationGeometry.Carrier.Frequency.jet_constrained

import Migration.DirectStress
import Migration.DirectBox

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {f : ℝ → ℝ} {k : ℝ}

/-- The two halves of the lifted tangent angle are reflections. -/
def Reflected (f : ℝ → ℝ) : Prop := ∃ c, ∀ x, f (x+period/2) = c-f x

namespace Reflected
variable (p : Reflected f)
include p

theorem periodic : Function.Periodic f period := by
  obtain ⟨c,e⟩ := p
  intro x
  rw [show x+period=x+period/2+period/2 by ring,e,e]
  ring

theorem flip (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    iteratedDeriv 1 f (x+period/2) = -iteratedDeriv 1 f x ∧
    iteratedDeriv 2 f (x+period/2) = -iteratedDeriv 2 f x := by
  obtain ⟨c,e⟩ := p
  have first (y : ℝ) : iteratedDeriv 1 f (y+period/2) = -iteratedDeriv 1 f y := by
    have d : Differentiable ℝ f := sm.differentiable (by simp)
    have a := (d (y+period/2)).hasDerivAt.comp y ((hasDerivAt_id' y).add_const (period/2))
    have b := (d y).hasDerivAt.const_sub c
    simp only [Function.comp_def,e,mul_one] at a
    rw [iteratedDeriv_one]
    exact a.unique b
  refine ⟨first x,?_⟩
  have a := (diff_jet sm 1 (x+period/2)).comp x ((hasDerivAt_id' x).add_const (period/2))
  have b := (diff_jet sm 1 x).neg
  simp only [Function.comp_def,first,mul_one] at a
  exact a.unique b

theorem stress_per (sm : ContDiff ℝ ∞ f) : Function.Periodic (stress f) (period/2) := by
  intro x
  rw [stress,stress,(p.flip sm x).1,(p.flip sm x).2]
  ring

theorem ramp (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    |integralStress f x-average (integralStress f)| ≤ stressMass f / 4 := by
  apply stress_bound sm (p.stress_per sm) _ x
  intro y
  dsimp only
  rw [(p.flip sm y).2,neg_sq]

end Reflected

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Reflected.periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Reflected.flip
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Reflected.stress_per
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Reflected.ramp

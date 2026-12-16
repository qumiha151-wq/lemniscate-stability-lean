import Migration.WaveGauge
import Migration.WavePoleDerivative

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Load
variable {p : Base} {v : ℝ → ℂ} {K : ℝ} (l : Load p v K) (x : ℝ)
include l

theorem regular_value : ‖regular p v x‖ ≤ (4*Real.pi+remCost)*K := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add (l.Abound x) ((mul_le_of_le_one_right (abs_nonneg _)
    (l.upper x)).trans (l.regular_ratio x))).trans
  exact le_of_eq (by ring)

theorem regular_derivative : ‖deriv (regular p v) x‖ ≤ (4*Real.pi+1+remSlope+remCost)*K := by
  have d := (l.dA x).differentiableAt.hasDerivAt.add ((l.rem_jet x).smul (p.dg x))
  change ‖deriv (A p v + remRatio p v • p.G) x‖ ≤ _
  rw [d.deriv,add_comm (remRatio p v x • -p.X x)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (l.first x) (norm_add_le _ _)).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_neg]
  apply (add_le_add le_rfl (add_le_add (l.bound_velocity x) ((mul_le_of_le_one_right (abs_nonneg _)
    (sizeX l.toAxes x)).trans (l.regular_ratio x)))).trans
  exact le_of_eq (by ring)

/-- A single fixed tangential profile times one scalar carries
    all nonuniform terms in the C¹ estimate. -/
theorem decomposition :
    ∃ f : Response p, Function.Periodic f.U T ∧ f.V = v ∧ ∀ z,
      f.U z = tilt p v • pole p z + regular p v z ∧
      ‖regular p v z‖ ≤ (4*Real.pi+remCost)*K ∧
      ‖deriv (regular p v) z‖ ≤ (4*Real.pi+1+remSlope+remCost)*K := by
  exact ⟨l.canonical,l.perU,rfl,fun z =>
    ⟨split p v z,l.regular_value z,l.regular_derivative z⟩⟩
end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.decomposition

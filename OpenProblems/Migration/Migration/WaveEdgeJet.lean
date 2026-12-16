import Migration.WaveEdgeData

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable (p : Base) (v : ℝ → ℂ) (x : ℝ)
def N := P p v x + p.δ * Real.cos x ^ 2 * Z p v x -
  Real.sin x * Real.cos x * (J p v x - p.δ * H p v x)
def DN := 2 * Real.sin x ^ 2 * J p v x + 2 * p.δ * Real.cos x ^ 2 * H p v x -
  2 * p.δ * Real.sin x * Real.cos x * Z p v x + Real.cos x * p.M x * (v x).re
def ratio := N p v x / p.M x
def dRatio := (DN p v x - p.H x * ratio p v x) / p.M x
def scalar := Real.cos x * (v x).re - dRatio p v x
def A : ℂ := ⟨-Real.cos x * J p v x, -Real.sin x * H p v x - Real.cos x * Z p v x⟩
def B : ℂ := ⟨Real.sin x * J p v x, -Real.cos x * H p v x + Real.sin x * Z p v x⟩
def U := A p v x + ratio p v x • p.G x
def W := B p v x - ratio p v x • p.X x

namespace Inputs
variable {p v} (d : Inputs p v)
include d

theorem perN : Function.Periodic (N p v) T := by
  intro z
  unfold N
  rw [d.perP z,d.perJ z,d.perH z,d.perZ z]
  unfold T
  rw [Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem perU : Function.Periodic (U p v) T := by
  intro z
  unfold U A ratio
  rw [d.perN z,d.perJ z,d.perH z,d.perZ z, Inverse.mp p z]
  unfold T
  rw [Real.sin_add_two_pi,Real.cos_add_two_pi,p.periodic z]

theorem dN : HasDerivAt (N p v) (DN p v x) x := by
  have c := Real.hasDerivAt_cos x
  have s := Real.hasDerivAt_sin x
  have l := ((d.dP x).add (((c.pow 2).const_mul p.δ).mul (d.dZ x))).sub
    ((s.mul c).mul ((d.dJ x).sub ((d.dH x).const_mul p.δ)))
  convert l using 1 <;> try rfl
  have e : q p v x = J p v x + p.δ * H p v x := (sub_add_cancel _ _).symm
  simp only [DN,Pi.mul_apply,Pi.sub_apply,Base.M,scal,d.gr,d.gi,e]
  norm_num
  linear_combination (J p v x + p.δ*H p v x) * Real.sin_sq_add_cos_sq x

theorem dr : HasDerivAt (ratio p v) (dRatio p v x) x := by
  have m := (p.positive x).ne'
  convert (d.dN x).div (p.first x) m using 1 <;> try rfl
  unfold dRatio ratio
  field_simp

end Inputs

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Inputs.dN

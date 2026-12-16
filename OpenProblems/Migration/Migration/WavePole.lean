import Migration.WaveEdgeSharp

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def factor := (Real.pi^2+Real.pi)/2
theorem factor_pos : 0 < factor := by unfold factor; positivity

variable (p : Base) (v : ℝ → ℂ) (x : ℝ)
def residual := N p v x + tilt p v/2 * Real.cos x
def remDer := DN p v x - tilt p v/2 * Real.sin x
def remRatio := residual p v x / p.M x
def pole := (-Real.cos x/(2*p.M x)) • p.G x
def regular := A p v x + remRatio p v x • p.G x

theorem split : U p v x = tilt p v • pole p x + regular p v x := by
  have m := (p.positive x).ne'
  have h : ratio p v x = tilt p v * (-Real.cos x/(2*p.M x)) + remRatio p v x := by
    unfold ratio remRatio residual
    field_simp
    ring
  unfold U pole regular
  rw [h]
  module

namespace Load
variable {p v} {K : ℝ} (l : Load p v K)
include l

theorem height_bound : |height p v| ≤ Real.pi*(Real.pi*K) := by
  have t : Function.Periodic (tangent p v) T := by
    intro z
    unfold tangent
    rw [l.per z,show p.G (z+T) = p.G z from p.periodic z]
  exact forward_bound (smooth_tangent p l.sm).continuous t l.mom.1 (fun z => (l.basic z).1) _

theorem tilt_bound : |tilt p v/2| ≤ factor*K := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have t := abs_add_le (height p v) (p.δ * Z p v Real.pi)
  rw [abs_mul,abs_of_pos p.pos] at t
  change |height p v + p.δ * Z p v Real.pi| / 2 ≤ _
  unfold factor
  linarith only [l.height_bound,t,l.Zbound Real.pi,
    mul_le_of_le_one_left (abs_nonneg (Z p v Real.pi)) l.top]

theorem remD : HasDerivAt (residual p v) (remDer p v x) x := by
  convert (l.dN x).add ((Real.hasDerivAt_cos x).const_mul (tilt p v/2)) using 1 <;> try rfl
  rw [remDer,mul_neg,sub_eq_add_neg]

theorem remBound : |remDer p v x| ≤ (slope+factor)*K*‖p.G x‖ := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add (l.DNbound x) (mul_le_mul l.tilt_bound (sin_bound l.toAxes x)
    (abs_nonneg _) (mul_nonneg factor_pos.le l.nonneg))).trans
  exact le_of_eq (by ring)
end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.split
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.tilt_bound
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.remBound

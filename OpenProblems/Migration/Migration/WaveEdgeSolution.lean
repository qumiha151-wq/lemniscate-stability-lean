import Migration.WaveEdgeFields

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {v : ℝ → ℂ}
namespace Inputs
variable (d : Inputs p v)
include d

theorem projection (x : ℝ) : 2 * scal (p.G x) (W p v x) = scalar p v x * p.M x := by
  rw [scalar,dRatio,sub_mul,div_mul_cancel₀ _ (p.positive x).ne']
  simp only [W,B,DN,Base.H,scal,Complex.sub_re,Complex.smul_re,Complex.sub_im,
    Complex.smul_im,smul_eq_mul,d.gr,d.gi,d.xr,d.xi]
  ring

def canonical (d : Inputs p v) : Response p where
  U := U p v
  V := v
  W := W p v
  d := scalar p v
  dx := d.dU
  dw := d.dW
  proj := d.projection

theorem norm_deriv (x : ℝ) : ‖deriv (U p v) x‖ = ‖W p v x‖ := reflection d.canonical x

end Inputs

theorem zero_N (p : Base) (v : ℝ → ℂ) : N p v 0 = -(tilt p v)/2 := by
  simp [N,P,Z,forward,anchored,start]

theorem pi_N (p : Base) (v : ℝ → ℂ) : N p v Real.pi = tilt p v/2 := by
  simp [N,P,Z,forward,anchored,tilt,height]
  ring

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Inputs.canonical
#print axioms MigrationGeometry.Wave.Plane.Tip.zero_N
#print axioms MigrationGeometry.Wave.Plane.Tip.pi_N

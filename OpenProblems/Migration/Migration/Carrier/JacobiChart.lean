import Migration.Carrier.TangentialRecovery

/-! # Exact first-order coordinates for the inhomogeneous Jacobi equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}

/-- The unknowns are dilatation, rotation and the two translation coordinates. -/
structure Chart (f a b x y : ℝ → ℝ) : Prop where
  da : ∀ s, HasDerivAt a (-p s * (f s/(2*stress^2))) s
  db : ∀ s, HasDerivAt b (k s^2 * (f s/(2*stress^2))) s
  dx : ∀ s, HasDerivAt x ((a s+k s*(f s/(2*stress^2)))*tx s - b s*ty s) s
  dy : ∀ s, HasDerivAt y ((a s+k s*(f s/(2*stress^2)))*ty s + b s*tx s) s

theorem Jet.chart (V : Jet) (h : ∀ s, V.J s = f s) :
    Chart f V.dil V.rot V.dx V.dy := by
  have i := stress_pos
  constructor
  · intro s
    apply (V.dil_d s).congr_deriv
    rw [h,ty]
    field_simp
  · intro s
    apply (V.rot_d s).congr_deriv
    rw [h,tx]
    field_simp
  · intro s
    apply (V.dx_d s).congr_deriv
    rw [h]
    ring
  intro s
  apply (V.dy_d s).congr_deriv
  rw [h]
  ring

namespace Chart

def h (x y : ℝ → ℝ) (s : ℝ) := tx s*x s + ty s*y s
def v (x y : ℝ → ℝ) (s : ℝ) := -ty s*x s + tx s*y s

theorem h_d (j : Chart f a b x y) (s : ℝ) :
    HasDerivAt (h x y) (k s*v x y s + a s+k s*(f s/(2*stress^2))) s := by
  apply (((tx_d s).mul (j.dx s)).add ((ty_d s).mul (j.dy s))).congr_deriv
  unfold v
  linear_combination (a s+k s*(f s/(2*stress^2))) * tangent_unit s

theorem v_d (j : Chart f a b x y) (s : ℝ) :
    HasDerivAt (v x y) (b s - k s*h x y s) s := by
  apply (((ty_d s).neg.mul (j.dx s)).add ((tx_d s).mul (j.dy s))).congr_deriv
  simp only [Pi.neg_apply,h]
  linear_combination b s * tangent_unit s

end Chart

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.chart
#print axioms MigrationGeometry.Carrier.Chart.h_d
#print axioms MigrationGeometry.Carrier.Chart.v_d

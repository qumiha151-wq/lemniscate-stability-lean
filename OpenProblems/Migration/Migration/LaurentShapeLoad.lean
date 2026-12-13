import Migration.LaurentPrimitiveCap
import Migration.ClosedReferenceDefect

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

open MigrationGeometry.Flow

def shapeLoad (V W J : ℝ) :=
  7*J + 16*(V*W) + 12*V^3 + (102/100)*(16*(W^2+V^4/2)+V*W)

/-- Closing the moving reference uses only pointwise derivative bounds of
orders one through three. P is the centered primitive of the scalar stress. -/
theorem shape_load {γ T : ℝ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (g : ℂ) (small : ‖g‖≤1/100) (v w j : ℝ → ℝ)
    (vel : ∀ x,deriv γ x=(ρ:ℂ)*(T x-g)) (unit : ∀x,‖T x‖=1)
    (turn : ∀x, HasDerivAt T ((v x:ℂ)*Complex.I*T x) x)
    (dv : ∀x, HasDerivAt v (w x) x) (dw : ∀x, HasDerivAt w (j x) x)
    {V W J : ℝ} (hv : ∀ x ∈ Icc 0 period, |v x|≤V)
    (hw : ∀ x ∈ Icc 0 period, |w x|≤W) (hj : ∀ x ∈ Icc 0 period, |j x|≤J)
    {P : ℝ → ℂ} (pr : MeanPrimitive (stressInput v w) P)
    {x : ℝ} (hx : x ∈ Icc 0 period) :
    |ρ^3*force γ x - (j x+(v x)^3/2)*inner ℝ (Complex.I*T x) (normal γ x)
      + ((P x).re - v x*w x)*inner ℝ (T x) (normal γ x)|
      ≤ ‖g‖ * shapeLoad V W J := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun y => (dv y).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun y => (dw y).continuousAt
  have s := (Complex.abs_re_le_norm (P x)).trans (stress_cap cv cw hv hw pr hx)
  have prod : |v x*w x| ≤ V*W := by
    rw [abs_mul]
    exact mul_le_mul (hv x hx) (hw x hx) (abs_nonneg _) ((abs_nonneg _).trans (hv x hx))
  have cub := pow_le_pow_left₀ (abs_nonneg _) (hv x hx) 3
  have u := (abs_sub (P x).re (v x*w x)).trans (add_le_add s prod)
  apply (closed_reference_force_defect hp g small v w j vel unit turn dv dw x _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg g)
  unfold shapeLoad
  linarith only [hj x hx,prod,cub,u]

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.shape_load

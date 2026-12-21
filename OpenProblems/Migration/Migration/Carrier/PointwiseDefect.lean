import Migration.Carrier.ProjectedVelocity

/-! # Exact pointwise defect identity for any nowhere-zero modulation at the evaluation point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {γ U Z : ℝ → ℂ} {x : ℝ}

/-- The slow velocity in the auxiliary equation. -/
def phaseRate (z a : ℂ) := conj a / (z * conj z ^ 3)

theorem weight_ne {z : ℂ} (h : z ≠ 0) : weight z ≠ 0 :=
  mul_ne_zero h (pow_ne_zero 2 (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr h))

theorem rate_eq {z : ℂ} (h : z ≠ 0) (a : ℂ) : weight z * phaseRate z a = conj (a/z) := by
  rw [phaseRate,weight,map_div₀]
  have c : conj z ≠ 0 := map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr h
  field_simp

theorem unique_rate {z : ℂ} (h : z ≠ 0) (a V : ℂ) :
    weight z * V = conj (a/z) ↔ V = phaseRate z a := by
  rw [← rate_eq h,mul_right_inj' (weight_ne h)]

def defect (γ : ℝ → ℂ) (x : ℝ) (V : ℂ) :=
  inner ℝ (Flow.normal γ x) V + Flow.force γ x

theorem split {a b : ℂ} (h : deriv γ = Z*T) (d : ContDiff ℝ ∞ Z) (v : Z x ≠ 0)
    (u : HasDerivAt (logSlope Z) a x) (w : HasDerivAt (deriv (logSlope Z)) b x) (V : ℂ) :
    ‖Z x‖^3 * defect γ x V =
      transverse x (weight (Z x) * V - ((3*stress:ℝ):ℂ)*conj (logSlope Z x)) +
        rest x (logSlope Z x) a b := by
  rw [defect,mul_add,projected h v,force_product h d v u w,transverse_sub,transverse_scale]
  ring

theorem reduced {a b : ℂ} (h : deriv γ = Z*T) (d : ContDiff ℝ ∞ Z) (v : Z x ≠ 0)
    (u : HasDerivAt (logSlope Z) a x) (w : HasDerivAt (deriv (logSlope Z)) b x) :
    ‖Z x‖^3 * defect γ x (((3*stress:ℝ):ℂ)*phaseRate (Z x) (deriv Z x)) =
      rest x (logSlope Z x) a b := by
  rw [split h d v u w,mul_left_comm,rate_eq v,logSlope,sub_self,transverse,mul_zero,
    Complex.zero_im,zero_add]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.unique_rate
#print axioms MigrationGeometry.Carrier.Modulation.split
#print axioms MigrationGeometry.Carrier.Modulation.reduced

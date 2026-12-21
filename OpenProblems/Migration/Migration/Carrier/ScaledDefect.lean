import Migration.Carrier.SlowRemainder

/-! # Pointwise cancellation for the actual geometric equation from a scaled jet, without cell averaging -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Scale
variable (D : Scale) (e : ℝ)

structure Matches (Z : ℝ → ℂ) (x : ℝ) : Prop where
  base : Z x = D.value e
  slope : deriv Z x = (e:ℂ) * D.slope e
  two : deriv (deriv Z) x = (e:ℂ)^2 * D.b
  three : deriv (deriv (deriv Z)) x = (e:ℂ)^2 * D.c

variable {D e}
variable {γ U Z : ℝ → ℂ} {x : ℝ}

theorem Matches.exact (h : Matches D e Z x) (w : deriv γ = Z*T) (d : ContDiff ℝ ∞ Z)
    (u : D.z ≠ 0) (v : D.value e ≠ 0) :
    ‖D.value e‖^3 * defect γ x (D.velocity e) =
      e * transverse x D.balance + e^2 * D.remainder e x := by
  have y : Z x ≠ 0 := h.base.symm ▸ v
  have m := Modulation.split w d y (log_first d y) (log_second d y) (D.velocity e)
  rw [logSlope,h.slope,h.base,h.two,h.three,D.first_scale,D.second_scale,D.quotient_scale] at m
  exact m.trans (D.exact_split e x u v)

/-- A smooth multiplier at step size zero on the domain of regular inputs. -/
def coefficient (D : Scale) (e x : ℝ) := D.remainder e x / (‖D.value e‖^3 * ‖D.z‖)

theorem Matches.balanced (h : Matches D e Z x) (w : deriv γ = Z*T) (d : ContDiff ℝ ∞ Z)
    (u : D.z ≠ 0) (v : D.value e ≠ 0)
    (r : D.V = ((3*stress:ℝ):ℂ)*phaseRate D.z D.a) :
    defect γ x (D.velocity e) / ‖D.z‖ = e^2 * D.coefficient e x := by
  have j := h.exact w d u v
  rw [(D.balance_eq u).mpr r,transverse,mul_zero,Complex.zero_im,mul_zero,zero_add] at j
  rw [coefficient,← mul_div_assoc,← j,mul_div_mul_left _ _ (pow_ne_zero 3 (norm_ne_zero_iff.mpr v))]

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.Matches.exact
#print axioms MigrationGeometry.Carrier.Modulation.Scale.Matches.balanced

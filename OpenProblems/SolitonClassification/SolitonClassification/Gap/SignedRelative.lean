import SolitonClassification.Gap.PrincipalOffset

/-! # Recover the signed real displacement from the complex return quotient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def coefficient := 3/16*(23/36-7*γ^2/4)

theorem coefficient_eq : coefficient=slopeGap/2 := by
  rw [coefficient,slopeGap,beta_value]
  ring

theorem coefficient_pos : 0<coefficient := by rw [coefficient_eq];exact div_pos slopeGap_pos two_pos

theorem im_eq (x h : ℝ) :
    (spinSlope x h).im=2*offset x*sinc (2*offset x)/(h*x) := by
  rw [spinSlope,←Complex.ofReal_mul,Complex.div_ofReal_im,read_sine]

namespace FineTurn
variable {x h : ℕ → ℝ} (a : FineTurn x h)
include a

theorem imag : Tendsto (fun n => (spinSlope (x n) (h n)).im) atTop (𝓝 slopeGap) := by
  have j := (Complex.continuous_im.tendsto _).comp a.limit
  simpa only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,zero_mul,
    add_zero,mul_one,Function.comp_def] using j

theorem signed : Tendsto (fun n => offset (x n)/x n/h n) atTop (𝓝 coefficient) := by
  have p := (continuous_sinc.tendsto _).comp a.residual
  rw [sinc_zero] at p
  have l := (a.imag.div_const 2).div p one_ne_zero
  rw [div_one,←coefficient_eq] at l
  apply l.congr'
  filter_upwards [a.active,p.eventually_ne one_ne_zero] with n k v
  simp only [Function.comp_apply] at v
  simp only [Pi.div_apply,Function.comp_apply,im_eq]
  have i := k.1
  have j := k.2
  field_simp

theorem delta : Tendsto (fun n => offset (x n)/x n) atTop (𝓝 0) := by
  have t := a.signed.mul a.small
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [a.active] with n v
  exact div_mul_cancel₀ _ v.2

end FineTurn

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.FineTurn.signed
#print axioms ClosedSimilarity.Limits.Selected.Gap.coefficient_pos

import LengthGrowth.ActualFlow.RotatingGrowth
import LengthGrowth.ActualFlow.RotatingBalance
import LengthGrowth.ActualFlow.IntrinsicCurve
import LengthGrowth.WeightedLengthComparison
noncomputable section
open scoped ComplexConjugate ContDiff
open FreeElasticScalar
namespace LengthGrowth.RotatingFront
open ActualFlow

def dilation (t : ℝ) := fourthRoot (1+2*t)

theorem dilation_pos {t : ℝ} (ht : 0 ≤ t) : 0 < dilation t :=
  fourthRoot_pos (by positivity)

theorem dilation_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt dilation (1/(2*dilation t^3)) t := by
  have h : HasDerivAt (fun x : ℝ => 1 + 2*x) 2 t := by
    simpa only [mul_one,id_eq] using (((hasDerivAt_id t).const_mul 2).const_add 1)
  apply ((fourthRoot_hasDerivAt (by positivity : 0 < 1+2*t)).comp t h).congr_deriv
  have hp := dilation_pos ht
  change 1 / (4*dilation t^3) * 2 = _
  field_simp
  ring

theorem clock_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt clock (1/dilation t^4) t := by
  have h : HasDerivAt (fun x : ℝ => 1+2*x) 2 t := by
    simpa only [mul_one,id_eq] using (((hasDerivAt_id t).const_mul 2).const_add 1)
  have hp : 0 < 1+2*t := by positivity
  apply ((h.log hp.ne').div_const 2).congr_deriv
  rw [dilation,fourthRoot_pow_four hp.le]
  ring

namespace Profile
variable (a : Profile)

def spin (t : ℝ) := Complex.exp ((-a.w*clock t : ℝ) * Complex.I)
def factor (t : ℝ) : ℂ := (dilation t : ℂ) * a.spin t

theorem spin_norm (t : ℝ) : ‖a.spin t‖ = 1 := by
  simp [spin,Complex.norm_exp]

theorem spin_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt a.spin (a.spin t * (-a.w * (1/dilation t^4 : ℝ) * Complex.I)) t := by
  have h := ((((clock_deriv ht).const_mul (-a.w)).ofReal_comp.mul_const Complex.I).cexp)
  unfold spin
  simpa only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_pow] using h

theorem factor_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt a.factor ((a.spin t / (dilation t : ℂ)^3) *
      (1/2-(a.w:ℂ)*Complex.I)) t := by
  apply ((dilation_deriv ht).ofReal_comp.mul (a.spin_deriv ht)).congr_deriv
  have hp : (dilation t : ℂ) ≠ 0 := by exact_mod_cast (dilation_pos ht).ne'
  push_cast
  field_simp
  ring

end Profile

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.Profile.factor_deriv

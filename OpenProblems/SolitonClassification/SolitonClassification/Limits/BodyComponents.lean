import SolitonClassification.Limits.OrientedPosition

/-! # Recover the exact two normalized load components -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Bearing
variable {t : ℝ} (d : 0<t)

include d

theorem rotation {σ R : ℝ} (i : σ=1 ∨ σ= -1) (r : 0<R) (b : ℝ) :
    let c := ((D*R:ℝ):ℂ)*
      (((sin b/t:ℝ):ℂ)-((σ*t*cos b:ℝ):ℂ)*Complex.I)*
      conj ((cos b:ℂ)+((σ*sin b:ℝ):ℂ)*Complex.I)
    c.re/R=x t b ∧ c.im/R=σ*y t b := by
  have k : σ^2=1 := by rcases i with rfl|rfl <;> norm_num
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_add,sub_zero,add_zero,zero_sub]
  constructor
  · rw [x,amplitude,sin_two_mul]
    field_simp
    linear_combination -D*t^2*cos b*sin b*k
  rw [y,amplitude,major,cos_two_mul]
  field_simp
  linear_combination -2*D*σ*sin_sq_add_cos_sq b

end Bearing

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Bearing.rotation

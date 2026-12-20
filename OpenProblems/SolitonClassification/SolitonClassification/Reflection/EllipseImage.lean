import SolitonClassification.Reflection.SharpDeparture

/-! # The physical ellipse in its principal frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

def ellipse (a ξ : ℝ) : ℂ := (D*sin ξ:ℝ)-((D*a*cos ξ:ℝ):ℂ)*Complex.I

def observe (z : State) : ℂ :=
  (√z.2.1.1:ℂ)*((z.1.1:ℂ)+(z.1.2:ℂ)*Complex.I)*spin z.2.1.2

theorem observe_c : Continuous observe := by
  unfold observe
  have := spin_c
  fun_prop

variable {a : ℝ} (b : 0<a)
include b

theorem real_coordinate (ξ : ℝ) :
    x a (Bearing.beta a ξ)*cos ξ-y a (Bearing.beta a ξ)*(a*sin ξ)=D*sin ξ := by
  have f : weight a ξ=cos ξ^2+a^2*sin ξ^2 := weight_sq a ξ
  have q := weight_pos ξ b
  apply mul_left_cancel₀ q.ne'
  linear_combination cos ξ*(body_x b ξ) - a*sin ξ*(body_y b ξ) -
    D*sin ξ*f - D*a^2*sin ξ*(sin_sq_add_cos_sq ξ)

theorem imag_coordinate (ξ : ℝ) :
    x a (Bearing.beta a ξ)*(a*sin ξ)+y a (Bearing.beta a ξ)*cos ξ= -(D*a*cos ξ) := by
  have f : weight a ξ=cos ξ^2+a^2*sin ξ^2 := weight_sq a ξ
  have q := weight_pos ξ b
  apply mul_left_cancel₀ q.ne'
  linear_combination a*sin ξ*(body_x b ξ) + cos ξ*(body_y b ξ) +
    D*a*cos ξ*f + D*a*cos ξ*(sin_sq_add_cos_sq ξ)

theorem observed (H : ℝ) : observe (orbit a H)=ellipse a (anomaly a H) := by
  let ξ := anomaly a H
  have h := Bearing.point b ξ
  have u : √(width a H)=ovalWeight a ξ := Real.sqrt_sq (Bearing.weight b ξ).le
  change (√(width a H):ℂ) * ((x a (Bearing.beta a ξ):ℂ)+
    (y a (Bearing.beta a ξ):ℂ)*Complex.I) * spin (Bearing.beta a ξ)=ellipse a ξ
  rw [u,spin_eq,ellipse]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    linear_combination (real_coordinate b ξ) + x a (Bearing.beta a ξ)*h.1 -
      y a (Bearing.beta a ξ)*h.2
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linear_combination (imag_coordinate b ξ) + x a (Bearing.beta a ξ)*h.2 +
    y a (Bearing.beta a ξ)*h.1

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.real_coordinate
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.imag_coordinate

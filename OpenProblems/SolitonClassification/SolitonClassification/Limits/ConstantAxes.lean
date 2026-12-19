import SolitonClassification.Limits.LoadFormula
import SolitonClassification.Limits.CircularFrame

/-! # Circular stress weights and the two possible constant transverse loads -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Ellipse.circle_weight {Y W : ℝ → ℂ} (a : Ellipse Y W) (h : ratio Y=1) (t : ℝ) :
    ‖W t‖=1 := by
  rw [←radius_sq,a.weight,h,weight_sq,one_pow,one_mul,cos_sq_add_sin_sq]

theorem Ellipse.circle_load {Y W : ℝ → ℂ} (a : Ellipse Y W) (h : ratio Y=1) :
    ∃ q : ℝ, q^2=3*γ ∧ ∀ t, Y t*conj (axis W t)=(q:ℂ)*Complex.I := by
  obtain ⟨σ,i,j⟩ := a.orientation
  have u := a.circle_frame h i j
  have k : (σ:ℂ)^2=1 := by rcases i with rfl|rfl <;> norm_num
  refine ⟨-σ*(3*omega0),?_,fun t => ?_⟩
  · rw [mul_pow,neg_sq,show σ^2=1 by rcases i with rfl|rfl <;> norm_num,one_mul,←freq]
    ring
  have v : Y t= -(σ:ℂ)*Complex.I*companion W t := by
    rw [(a.2.2.2.2.2.2 t).2.1,(a.2.2.2.2.2.2 t).2.2,u]
    have e : (σ:ℂ)^2*Complex.I^2= -1 := by rw [k,Complex.I_sq,one_mul]
    linear_combination companion W 0*sin (angleFrom W 0 t)*e
  have m := (a.2.2.2.2.2.2 t).1
  have b : axis W t*conj (axis W t)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,axis_unit m,one_pow,Complex.ofReal_one]
  rw [v,companion_axis m,radius,a.circle_weight h,Real.sqrt_one,mul_one]
  push_cast
  linear_combination -3*(σ:ℂ)*Complex.I*omega0*b

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.circle_load

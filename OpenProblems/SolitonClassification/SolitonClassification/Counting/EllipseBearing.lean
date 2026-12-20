import SolitonClassification.Counting.EllipseReading

/-! # Coincident limiting positions have identical unit directions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

theorem components_ne {σ t : ℝ} (s : Sign σ) (i : 0<t) :
    Selected.amplitude t+major t≠0 ∧ σ*(Selected.amplitude t-major t)≠0 := by
  have a : Selected.amplitude t+major t=D/t := by
    unfold Selected.amplitude major;field_simp;ring
  have b : Selected.amplitude t-major t= -(D*t) := by
    unfold Selected.amplitude major;field_simp;ring
  rw [a,b]
  have := D_pos
  exact ⟨by positivity,mul_ne_zero s.ne (neg_ne_zero.mpr (by positivity))⟩

theorem polar_cancel {a b x y : ℝ} (i : 0<a) (j : 0<b)
    (h : a*sin x=b*sin y) (k : a*cos x=b*cos y) :
    sin x=sin y ∧ cos x=cos y := by
  have p (w t : ℝ) : (w*sin t)^2+(w*cos t)^2=w^2 := by
    rw [mul_pow,mul_pow,←mul_add,sin_sq_add_cos_sq,mul_one]
  have e := p a x
  rw [h,k,p] at e
  have z := (sq_eq_sq₀ j.le i.le).mp e
  subst b
  exact ⟨mul_left_cancel₀ i.ne' h,mul_left_cancel₀ i.ne' k⟩

theorem same_bearing {σ t x y : ℝ} (s : Sign σ) (i : 0<t)
    (e : ovalPosition σ t x=ovalPosition σ t y) :
    sin (Reflection.bearing t x)=sin (Reflection.bearing t y) ∧
    cos (Reflection.bearing t x)=cos (Reflection.bearing t y) := by
  obtain ⟨m,n⟩ := components_ne s i
  obtain ⟨a,b⟩ := position_components s t x
  rw [e,(position_components s t y).1] at a
  rw [e,(position_components s t y).2] at b
  exact polar_cancel (Real.sqrt_pos.mpr (width_pos i x)) (Real.sqrt_pos.mpr (width_pos i y))
    (mul_left_cancel₀ m a.symm) (mul_left_cancel₀ n b.symm)

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.same_bearing

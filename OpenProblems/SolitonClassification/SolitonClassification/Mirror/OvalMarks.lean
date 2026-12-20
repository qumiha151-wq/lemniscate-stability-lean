import SolitonClassification.Mirror.PhysicalFlight

/-! # A zero of the horizontal coordinate on a noncircular ellipse is an axis -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem axis_on_oval {t : ℝ} (h : Axis t) {r : ℝ}
    (z : Selected.x t (Bearing.beta t r)=0) :
    (ovalWeight t r^2=1 ∧ Selected.y t (Bearing.beta t r)= -D*t) ∨
    (ovalWeight t r^2=t^2 ∧ Selected.y t (Bearing.beta t r)= -D*t⁻¹) := by
  have i := h.1
  have d := D_pos
  have w : 1-t^2≠0 := sub_ne_zero.mpr (fun b =>
    h.2.1 ((sq_eq_sq₀ i.le zero_le_one).mp (by rw [←b,one_pow])))
  have j : Selected.amplitude t≠0 := div_ne_zero (mul_ne_zero d.ne' w) (by positivity)
  obtain ⟨c,s⟩ := Bearing.point i r
  rw [Selected.x,sin_two_mul] at z
  rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left j) with a|a
  · have k := (mul_eq_zero.mp a).resolve_left (by norm_num)
    rw [k,mul_zero] at s
    have e := (mul_eq_zero.mp s.symm).resolve_left i.ne'
    left
    constructor
    · rw [weight_sq,e];nlinarith [sin_sq_add_cos_sq r,sq_nonneg (sin r)]
    have u := sin_sq_add_cos_sq (Bearing.beta t r)
    rw [k,zero_pow (by decide : (2:ℕ)≠0),zero_add] at u
    rw [Selected.y,cos_two_mul,u,Selected.amplitude,Selected.major]
    field_simp
    ring
  rw [a,mul_zero] at c
  have e := c.symm
  right
  constructor
  · have u : sin r^2=1 := by simpa only [e,zero_pow (by decide : (2:ℕ)≠0),add_zero] using sin_sq_add_cos_sq r
    rw [weight_sq,e,u];ring
  rw [Selected.y,cos_two_mul,a,Selected.amplitude,Selected.major]
  field_simp
  ring

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.axis_on_oval

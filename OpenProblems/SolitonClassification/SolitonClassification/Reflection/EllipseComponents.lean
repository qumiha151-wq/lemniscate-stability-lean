import SolitonClassification.Reflection.EllipseParameter

/-! # Body coordinates and the conserved circle in the moving frame -/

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

variable {t : ℝ} (d : 0<t)
include d

theorem body_x (ξ : ℝ) :
    weight t ξ*x t (Bearing.beta t ξ)=D*(1-t^2)*sin ξ*cos ξ := by
  obtain ⟨f,g⟩ := Bearing.point d ξ
  rw [weight,x,sin_two_mul,amplitude]
  have u := congrArg₂ (·*·) g f
  field_simp
  linear_combination D*(1-t^2)*u

theorem body_y (ξ : ℝ) :
    weight t ξ*y t (Bearing.beta t ξ)= -D*t := by
  obtain ⟨f,_⟩ := Bearing.point d ξ
  rw [weight,y,cos_two_mul,amplitude,major]
  have u := congrArg (·^2) f
  rw [mul_pow] at u
  field_simp
  linear_combination 2*D*(1-t^2)*u - 2*D*(weight_sq t ξ) - 2*D*t^2*(sin_sq_add_cos_sq ξ)

theorem body_circle (β : ℝ) :
    3*γ+x t β^2+y t β^2+2*major t*y t β=0 := by
  rw [x,y]
  linear_combination (amplitude t)^2*(sin_sq_add_cos_sq (2*β)) - (major_sq d)

theorem heading_velocity (H : ℝ) :
    omega0*t/(weight t (anomaly t H))^2 =
      (1/weight t (anomaly t H))*(-y t (bearing t H)/3) := by
  have u := body_y d (anomaly t H)
  have q := weight_pos (anomaly t H) d
  rw [bearing]
  rw [D] at u
  field_simp
  linarith

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.body_x
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.body_y
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.heading_velocity

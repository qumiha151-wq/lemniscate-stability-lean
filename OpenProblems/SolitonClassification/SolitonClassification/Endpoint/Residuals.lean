import SolitonClassification.Endpoint.Bernstein

/-! # Correlated errors and the root correction -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

namespace Box
variable {a t : ℝ} (h : Box a t)
include h

theorem y_min : 0 < 1+y a t := by linarith [h.yp]
theorem delta_eq :
    δ a t = -(a*U a t^2)*(2+y a t)/(2*y a t*(1+y a t)^2) := by
  have i := h.yp
  have z := h.y_min
  unfold δ
  field_simp
  linear_combination -U a t*(2+y a t)*h.y2

theorem delta_bound : |δ a t| ≤ 0.002 := by
  have i := h.yp
  have j := h.y_min
  rw [h.delta_eq,abs_div,abs_of_pos (by positivity : 0 < 2*y a t*(1+y a t)^2),
    div_le_iff₀ (by positivity),abs_mul,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg (U a t)),
    abs_of_pos (by positivity : 0 < 2+y a t)]
  have u := mul_le_mul h.small
    (show 2+y a t ≤ 3.04 by linarith [h.y_range]) (by positivity) (by norm_num)
  linarith [mul_le_mul (show 0.98 ≤ y a t from h.y_range.1)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.98) (by linarith [h.y_range] : 1.98 ≤ 1+y a t) 2)
    (by positivity) i.le]

theorem polyG_le : |polyG a t/H a| ≤ 0.00855 := by
  rw [abs_div,abs_of_pos h.hp,div_le_iff₀ h.hp]
  linarith [h.polyG_bound,h.H_range]
theorem polyA_le : |polyA a t/H a| ≤ 0.0102 := by
  rw [abs_div,abs_of_pos h.hp,div_le_iff₀ h.hp]
  linarith [h.polyA_bound,h.H_range]

end Box

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Box
variable {a t : ℝ} (h : Box a t)
include h

theorem g_identity : r₂ a t =
    a*(y a t*(polyG a t/H a+δ a t)) := by
  have i := h.yp
  have j := h.hp
  have l := h.y_min
  have m : polyG a t/H a = g a t+U a t/2 := by
    unfold polyG U
    field_simp
  rw [m,r₂,δ]
  field_simp
  linarith [h.y2]

theorem source_eq : r₁ a t = a/D a*(A a t+P a t*U a t/(y a t*(1+y a t))) := by
  have i := h.yp
  have j := h.dp
  have l := h.y_min
  have e : H a*t^2+a*b₁ a t=P a t+a*A a t := by unfold H P A;ring
  rw [r₁,source,e,rho]
  field_simp
  linear_combination P a t * h.y2

theorem r_identity : r₁ a t-rho a t*r₂ a t/2 =
    a*((polyA a t/H a+P a t*δ a t/2)/D a) := by
  have i := h.yp
  have j := h.dp
  have l := h.y_min
  have v := h.hp
  have m : polyG a t/H a = g a t+U a t/2 := by
    unfold polyG U
    field_simp
  have n : polyA a t/H a = A a t+P a t*(U a t/2-g a t)/2 := by
    unfold polyA U
    field_simp
  rw [h.source_eq,h.g_identity,m,n,rho,δ]
  field_simp
  ring

end Box

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Box
variable {a t : ℝ} (h : Box a t)
include h

theorem r₂_bound : |r₂ a t| ≤ 0.011* |a| := by
  rw [h.g_identity,abs_mul,mul_comm 0.011]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_mul,abs_of_pos h.yp]
  have k := (abs_add_le _ _).trans (add_le_add h.polyG_le h.delta_bound)
  linarith [mul_le_mul h.y_range.2 k (abs_nonneg _) (by norm_num)]
theorem r_bound : |r₁ a t-rho a t*r₂ a t/2| ≤ 0.008* |a| := by
  rw [h.r_identity,abs_mul,mul_comm 0.008]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_div,abs_of_pos h.dp,div_le_iff₀ h.dp]
  apply (abs_add_le _ _).trans
  rw [abs_div (P a t*δ a t),abs_of_pos (two_pos : (0:ℝ)<2),abs_mul]
  linarith [mul_le_mul h.P_range h.delta_bound (abs_nonneg _) (by norm_num),
    h.D_range,h.polyA_le]

end Box

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Box.delta_bound
#print axioms ClosedSimilarity.Endpoint.Box.g_identity
#print axioms ClosedSimilarity.Endpoint.Box.r_identity
#print axioms ClosedSimilarity.Endpoint.Box.r₂_bound
#print axioms ClosedSimilarity.Endpoint.Box.r_bound

import LengthGrowth.Winding.Contact

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
variable {a : Profile}

theorem level_eq (a : Profile) (r s : ℝ) :
    level a r s = (‖body a s‖^2 - r^2)/2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold level U V
  ring

/-- Fourth-order contact with a centred circle forces unit radius.
In fact only the first, second and fourth derivatives are needed. -/
theorem fourth_contact {x : ℝ} (hu : U a x = 0)
    (he : accel a x = 0) (hh : fourth a x = 0) :
    ‖body a x‖^2 = 1 := by
  unfold fourth at hh
  rw [he,force_id,hu] at hh
  have hj : a.k x * V a x = -1 := by unfold accel at he; linarith
  have hz : (V a x)^2 = (a.k x)^2 := by
    linarith only [hh,congrArg (fun y : ℝ => (a.k x)^2*y) hj]
  have hz' : (V a x)^2*(V a x)^2 = 1 := by
    calc
      _ = ((a.k x)*V a x)^2 := by rw [mul_pow,hz]
      _ = 1 := by rw [hj]; norm_num
  have hu' : (U a x)^2+(V a x)^2 = 1 := by
    rw [hu]
    nlinarith [sq_nonneg (V a x)]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simpa only [U,V,sq] using hu'

theorem outside_isolated (ha : Matching.Front a) {r : ℝ} (hr : 1 < r) (x : ℝ) :
    ¬ Accumulation (level a r) x := by
  intro h
  have h₀ := h.value (level_d ha r x).continuousAt
  have h₁ := h.rolle (level_d ha r)
  have h₂ : Accumulation (accel a) x := h₁.rolle (u_deriv ha)
  have h₃ := h₂.rolle (accel_d ha)
  have h₄ := h₃.rolle (third_d ha)
  have u := fourth_contact (h₁.value (u_deriv ha x).continuousAt)
    (h₂.value (accel_d ha x).continuousAt) (h₄.value (fourth_c ha x))
  rw [level_eq,u] at h₀
  nlinarith

theorem finite_outer (ha : Matching.Front a) {C r : ℝ} (h : RoundEnd a.k (body a) C)
    (hr : 1 < r) : {s : ℝ | 0 ≤ s ∧ ‖body a s‖ = r}.Finite := by
  have ht : Tendsto (fun s : ℝ => C * tail s) atTop (𝓝 0) := by
    simpa using (tail_limits (L := id) tendsto_id).1.const_mul C
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (r-1) (by linarith))
  apply (finite_level (b := b) (outside_isolated ha hr)).subset
  rintro s ⟨hs,eq⟩
  refine ⟨⟨hs,?_⟩,by rw [level_eq,eq]; ring⟩
  by_contra! l
  have u := (h.tail s hs).trans_lt (hb s l.le)
  have z := norm_le_norm_sub_add (body a s) (-Complex.I)
  rw [sub_neg_eq_add,norm_neg,Complex.norm_I,eq] at z
  linarith

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.fourth_contact
#print axioms LengthGrowth.Winding.outside_isolated
#print axioms LengthGrowth.Winding.finite_outer

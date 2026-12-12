import LengthGrowth.ActualFlow.RowsRoots
import Mathlib.Tactic.Positivity
noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 900000

def scale (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖)
theorem scale_ge (z : ℂ) : 1 ≤ scale z := by
  exact Real.one_le_sqrt.mpr (by linarith [norm_nonneg z])
theorem scale_sq (z : ℂ) : (scale z)^2 = 1 + ‖z‖ :=
  Real.sq_sqrt (by positivity)

theorem energy_scalar {z : ℂ} (hz : -(1/4) ≤ z.re) {X Y F : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ F)
    (h : ‖(z+7/16)*(X:ℂ)^2 + (Y:ℂ)^2‖ ≤ X*F) :
    Y^2 + 3/16*X^2 ≤ X*F ∧ X ≤ 16/3*F ∧ (1+‖z‖)*X ≤ 10*F ∧ scale z*Y ≤ 4*F := by
  have h₁ := (Complex.re_le_norm _).trans h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at h₁
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at h₁
  norm_num at h₁
  have en : Y^2 + 3/16*X^2 ≤ X*F := by
    linarith only [h₁, mul_le_mul_of_nonneg_right hz (sq_nonneg X)]
  have ex : X ≤ 16/3*F := by
    by_contra! h'
    nlinarith only [en,sq_nonneg Y,mul_lt_mul_of_pos_right h' (show 0 < X by linarith)]
  have ez : (1+‖z‖)*X ≤ 10*F := by
    rcases hx.eq_or_lt with h0|hp
    · rw [← h0,mul_zero]
      positivity
    have ep : ‖z+7/16‖*X^2 ≤ X*F + Y^2 := by
      have a := norm_sub_le ((z+7/16)*(X:ℂ)^2 + (Y:ℂ)^2) ((Y:ℂ)^2)
      rw [add_sub_cancel_right,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy] at a
      exact a.trans (add_le_add_left h _)
    have es : ‖z+7/16‖*X ≤ 2*F := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [ep,en,sq_nonneg X]
    have ea : ‖z‖ ≤ ‖z+7/16‖ + 7/16 := by
      have ea := norm_sub_le (z+7/16) (7/16:ℂ)
      rw [add_sub_cancel_right] at ea
      norm_num at ea
      exact ea
    linarith only [mul_le_mul_of_nonneg_right ea hx,es,ex,hf]
  refine ⟨en,ex,ez,?_⟩
  have ey : Y^2 ≤ X*F := by linarith only [en,sq_nonneg X]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,scale_sq]
  linarith only [mul_le_mul_of_nonneg_left ey (show 0 ≤ 1+‖z‖ by positivity),
    mul_le_mul_of_nonneg_right ez hf,sq_nonneg F]

theorem derivative_scalar {z : ℂ} (hz : -(1/4) ≤ z.re) {X Y F P Q : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ F) (hq : 0 ≤ Q)
    (h : ‖(z+7/16)*(X:ℂ)^2 + (Y:ℂ)^2‖ ≤ X*F)
    (h₁ : P^2 ≤ 5/4*X^2 + X*Y) (h₂ : Q ≤ Y + 5/4*X) :
    P ≤ 61/10*F ∧ (1+‖z‖)*X ≤ 10*F ∧ scale z*(X+P+Q) ≤ 40*F ∧ Q ≤ 17*F := by
  obtain ⟨en,ex,ez,ey⟩ := energy_scalar hz hx hy hf h
  have hP : P ≤ 61/10*F := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₁,en,sq_nonneg (X-13*Y),sq_le_sq₀ hx (show 0 ≤ 16/3*F by positivity) |>.mpr ex,
      mul_le_mul_of_nonneg_right ex hf,sq_nonneg F]
  have ha := scale_ge z
  have hb : scale z ≤ 1 + ‖z‖ := by nlinarith only [ha,scale_sq z]
  have hX := (mul_le_mul_of_nonneg_right hb hx).trans ez
  have hQ : scale z*Q ≤ 17*F := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans ha),hX,ey,hf]
  have hY : Y ≤ 3*F := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [en,sq_nonneg X,mul_le_mul_of_nonneg_right ex hf,sq_nonneg F]
  have hT : scale z*P ≤ 10*F := by
    have hd : 5/4*X+Y ≤ 10*F := by linarith only [ex,hY,hf]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,scale_sq]
    have hl : P^2 ≤ X*(10*F) := by linarith only [h₁,mul_le_mul_of_nonneg_left hd hx]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+‖z‖ by positivity),
      mul_le_mul_of_nonneg_right ez hf]
  exact ⟨hP,ez,by linarith only [hX,hT,hQ,hf],(le_mul_of_one_le_left hq ha).trans hQ⟩

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.derivative_scalar

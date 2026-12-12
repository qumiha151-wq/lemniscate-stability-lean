import LengthGrowth.ActualFlow.ShortLinear
noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Matching Tail

abbrev Frame := V2 →L[ℝ] State

def head4 : State →L[ℝ] V4 := Tail.quad (row 0) (row 1) (row 2) (row 3)

theorem head4_bound (x : State) (h : x 4 = 0) : ‖x‖ ≤ ‖head4 x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact coord4 (head4 x) 0
  · exact coord4 (head4 x) 1
  · exact coord4 (head4 x) 2
  · exact coord4 (head4 x) 3
  · change |x 4| ≤ _
    rw [h,abs_zero]
    apply norm_nonneg

def remainder (Y d : State) : V4 :=
  ![0, -(3/2)*Y 0*d 0^2 - d 0^3/2, d 0*d 3, -(d 0)*d 2]

private theorem cubic_factor {k x y b : ℝ} (hk : |k| ≤ 12/5)
    (hx : |x| ≤ b) (hy : |y| ≤ b) (hb : b ≤ 1/10) :
    |-(3/2)*k*(x+y) - (x*x+x*y+y*y)/2| ≤ 8*b := by
  have h := (abs_nonneg x).trans hx
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul,abs_mul,abs_neg]
  norm_num
  have sum : |x+y| ≤ b+b := (abs_add_le ..).trans (add_le_add hx hy)
  have prod : |x*x+x*y+y*y| ≤ b*b+b*b+b*b := by
    apply (abs_add_le ..).trans
    apply add_le_add
    · apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      gcongr
    · rw [abs_mul]
      gcongr
  calc
    _ ≤ 3/2*(12/5)*(b+b)+(b*b+b*b+b*b)/2 := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hb h,h]

theorem remainder_lip {Y d e : State} {b : ℝ} (hk : |Y 0| ≤ 12/5)
    (hb : b ≤ 1/10) (hd : ‖d‖ ≤ b) (he : ‖e‖ ≤ b) :
    ‖remainder Y d - remainder Y e‖ ≤ 8*b*‖d-e‖ := by
  have h := (norm_nonneg d).trans hd
  have hx (i) := (coord d i).trans hd
  have hy (i) := (coord e i).trans he
  have hu (i) : |d i-e i| ≤ ‖d-e‖ := coord (d-e) i
  have prod (i : Fin 5) : |d 0*d i-e 0*e i| ≤ 8*b*‖d-e‖ := by
    rw [show d 0*d i-e 0*e i = (d 0-e 0)*d i + e 0*(d i-e i) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hu 0) (hx i) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (hy 0) (hu i) (abs_nonneg _) h)).trans
      (by nlinarith only [mul_nonneg h (norm_nonneg (d-e))])
  apply le4
  · simp only [Pi.sub_apply]
    change |(0:ℝ)-0| ≤ _
    rw [sub_zero,abs_zero]
    positivity
  · change |-(3/2)*Y 0*d 0^2-d 0^3/2 - (-(3/2)*Y 0*e 0^2-e 0^3/2)| ≤ _
    rw [show -(3/2)*Y 0*d 0^2-d 0^3/2 - (-(3/2)*Y 0*e 0^2-e 0^3/2) =
      (-(3/2)*Y 0*(d 0+e 0)-(d 0*d 0+d 0*e 0+e 0*e 0)/2)*(d 0-e 0) by ring, abs_mul]
    exact mul_le_mul (cubic_factor hk (hx 0) (hy 0) hb) (hu 0) (abs_nonneg _) (by positivity)
  · exact prod 3
  · change |-(d 0)*d 2 - -(e 0)*e 2| ≤ _
    rw [neg_mul,neg_mul,neg_sub_neg,abs_sub_comm]
    exact prod 2

theorem remainder_bound {Y d : State} {b : ℝ} (hk : |Y 0| ≤ 12/5)
    (hb : b ≤ 1/10) (hd : ‖d‖ ≤ b) : ‖remainder Y d‖ ≤ 8*b^2 := by
  have h := (norm_nonneg d).trans hd
  have hz : remainder Y 0 = 0 := by apply eq4 <;> simp [remainder]
  have l := remainder_lip hk hb hd (show ‖(0:State)‖ ≤ b by simpa)
  rw [hz,sub_zero,sub_zero] at l
  rw [sq,←mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_left hd (by positivity))

def tangent (Y : State) : State →L[ℝ] V4 :=
  Tail.quad (row 1) (row 2 - (3/2*Y 0^2) • row 0)
    (Y 3 • row 0 + Y 0 • row 3 + row 4) ((-Y 2) • row 0 - Y 0 • row 2)

def defects (Y dY : State) (W dW : Frame) (v : V2) :=
  head4 (motion Y - dY) + ((tangent Y).comp W - head4.comp dW) v

def Residual (Y dY : State) (W dW : Frame) (ε : ℝ) :=
  ‖head4 (motion Y - dY)‖ + shot * ‖(tangent Y).comp W - head4.comp dW‖ ≤ ε

theorem error_identity (Y dY : State) (W dW : Frame) (v : V2) (y : State)
    (hw : y 4 = Y 4 + W v 4) :
    head4 (motion y - dY - dW v) - lin Y (head4 (y-Y-W v)) =
      defects Y dY W dW v + remainder Y (y-Y) := by
  apply eq4 <;> simp [head4,lin,defects,tangent,remainder,motion,hw] <;> ring!

theorem lin_sub (Y : State) (x z : V4) : lin Y (x-z) = lin Y x - lin Y z := by
  apply eq4 <;> simp [lin] <;> ring

variable {Y dY : State} {W dW : Frame} {ε : ℝ}

theorem Residual.size (r : Residual Y dY W dW ε) {v : V2} (hv : ‖v‖ ≤ shot) :
    ‖defects Y dY W dW v‖ ≤ ε := by
  refine (norm_add_le ..).trans (le_trans ?_ r)
  apply add_le_add le_rfl
  rw [mul_comm]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem Residual.lip (r : Residual Y dY W dW ε) (v u : V2) :
    ‖defects Y dY W dW v - defects Y dY W dW u‖ ≤ ε * (‖v-u‖/shot) := by
  unfold defects
  rw [add_sub_add_left_eq_sub,←map_sub]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [←mul_div_assoc,le_div_iff₀ shot_pos,mul_comm _ shot,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans r) (norm_nonneg _)

/-- How a bound on the four coordinates controls the full increment. -/
theorem increment {d : State} {Z : ℝ} (hW : ‖W‖ ≤ Z) {v : V2}
    (h : d 4 = W v 4) (c : Control) :
    ‖d‖ ≤ Z * ‖v‖ + c.rho (head4 (d-W v)) := by
  have hw : (d-W v) 4 = 0 := sub_eq_zero.mpr h
  have p := (W.le_opNorm v).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg v))
  have q := (head4_bound _ hw).trans (c.lower _)
  simpa only [add_sub_cancel] using (norm_add_le (W v) (d-W v)).trans (add_le_add p q)

end LengthGrowth.RotatingFront.Short

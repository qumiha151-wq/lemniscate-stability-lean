import CentroidEscape.Intrinsic.Comparison
import Mathlib.Tactic.GCongr

/-! A Lipschitz bound for the nonlinear remainder. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

theorem le_four {x : FourVec} {b : ℝ}
    (h₀ : |x 0| ≤ b) (h₁ : |x 1| ≤ b) (h₂ : |x 2| ≤ b) (h₃ : |x 3| ≤ b) : ‖x‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h₀)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem eq_four {x y : FourVec}
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2) (h₃ : x 3 = y 3) :
    x = y := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem coord_four (x : FourVec) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

def remainder (k : ℝ) (d : FourVec) : FourVec :=
  ![0, -(3/2)*k*d 0^2 - d 0^3/2, d 0*d 3, -(d 0)*d 2]

theorem cubic_factor {k x y b : ℝ} (hk : |k| ≤ 10)
    (hx : |x| ≤ b) (hy : |y| ≤ b) (hb : b ≤ 1/10) :
    |-(3/2)*k*(x+y) - (x*x+x*y+y*y)/2| ≤ 31*b := by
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
    _ ≤ 3/2*(10)*(b+b)+(b*b+b*b+b*b)/2 := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hb h,h]

theorem remainder_lip {k : ℝ} {d e : FourVec} {b : ℝ} (hk : |k| ≤ 10)
    (hb : b ≤ 1/10) (hd : ‖d‖ ≤ b) (he : ‖e‖ ≤ b) :
    ‖remainder k d - remainder k e‖ ≤ 31*b*‖d-e‖ := by
  have h := (norm_nonneg d).trans hd
  have hx (i) := (coord_four d i).trans hd
  have hy (i) := (coord_four e i).trans he
  have hu (i) : |d i-e i| ≤ ‖d-e‖ := coord_four (d-e) i
  have prod (i : Fin 4) : |d 0*d i-e 0*e i| ≤ 31*b*‖d-e‖ := by
    rw [show d 0*d i-e 0*e i = (d 0-e 0)*d i + e 0*(d i-e i) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hu 0) (hx i) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (hy 0) (hu i) (abs_nonneg _) h)).trans
      (by nlinarith only [mul_nonneg h (norm_nonneg (d-e))])
  apply le_four
  · simp only [Pi.sub_apply]
    change |(0:ℝ)-0| ≤ _
    rw [sub_zero,abs_zero]
    positivity
  · change |-(3/2)*k*d 0^2-d 0^3/2 - (-(3/2)*k*e 0^2-e 0^3/2)| ≤ _
    rw [show -(3/2)*k*d 0^2-d 0^3/2 - (-(3/2)*k*e 0^2-e 0^3/2) =
      (-(3/2)*k*(d 0+e 0)-(d 0*d 0+d 0*e 0+e 0*e 0)/2)*(d 0-e 0) by ring, abs_mul]
    exact mul_le_mul (cubic_factor hk (hx 0) (hy 0) hb) (hu 0) (abs_nonneg _) (by positivity)
  · exact prod 3
  · change |-(d 0)*d 2 - -(e 0)*e 2| ≤ _
    rw [neg_mul,neg_mul,neg_sub_neg,abs_sub_comm]
    exact prod 2

theorem remainder_bound {k : ℝ} {d : FourVec} {b : ℝ} (hk : |k| ≤ 10)
    (hb : b ≤ 1/10) (hd : ‖d‖ ≤ b) : ‖remainder k d‖ ≤ 31*b^2 := by
  have h := (norm_nonneg d).trans hd
  have hz : remainder k 0 = 0 := by apply eq_four <;> simp [remainder]
  have l := remainder_lip hk hb hd (show ‖(0:FourVec)‖ ≤ b by simpa)
  rw [hz,sub_zero,sub_zero] at l
  rw [sq,←mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_left hd (by positivity))

end

end CentroidEscape.Intrinsic

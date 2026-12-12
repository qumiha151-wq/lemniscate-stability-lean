import LengthGrowth.ActualFlow.ShortKernel

noncomputable section
namespace LengthGrowth.RotatingFront.Short
open Tail

/- Bounds for the actual reaction on the enlarged tube. -/
theorem cubic_bound {u : ℝ} (hu : |u| ≤ tube) : |cubic u| ≤ 2*tube*|u| := by
  have h : |u| ≤ 1 := hu.trans (by norm_num [tube])
  rw [show cubic u = -((3+u)/2)*u*u by unfold cubic; ring,
    abs_mul,abs_mul,abs_neg,abs_div]
  have a : |3+u|/|(2:ℝ)| ≤ 2 := by
    norm_num
    linarith [abs_add_le 3 u,show |(3:ℝ)| = 3 by norm_num]
  gcongr

theorem cubic_lip {u v : ℝ} (hu : |u| ≤ tube) (hv : |v| ≤ tube) :
    |cubic u-cubic v| ≤ 5*tube*|u-v| := by
  rw [show cubic u-cubic v =
    -((3*(u+v)+(u*u+u*v+v*v))/2)*(u-v) by unfold cubic; ring]
  rw [abs_mul,abs_neg,abs_div]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h (x y : ℝ) (hx : |x| ≤ tube) (hy : |y| ≤ tube) : |x*y| ≤ tube := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) tube_pos.le).trans (by norm_num [tube])
  have hs := abs_add_le (3*(u+v)) (u*u+u*v+v*v)
  rw [abs_mul,show |(3:ℝ)| = 3 by norm_num] at hs
  rw [show |(2:ℝ)| = 2 by norm_num]
  linarith only [hs, abs_add_le u v, hu, hv,abs_add_le (u*u+u*v) (v*v),
    abs_add_le (u*u) (u*v), h u u hu hu,h u v hu hv,h v v hv hv,tube_pos]

theorem poly_bound (x : V4) (z : ℝ) (hx : ‖x‖ ≤ tube) (hz : |z| ≤ shot) :
    ‖reaction x z‖ ≤ (2*tube+shot)*‖x‖ := by
  have hb := tube_pos
  have hr := shot_pos
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2*tube+shot)*‖x‖)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · apply (cubic_bound ((coord4 x 0).trans hx)).trans
    exact mul_le_mul (by linarith) (coord4 x 0) (abs_nonneg _) (by positivity)
  · change |x 0*(x 3-z)| ≤ _
    rw [abs_mul,mul_comm]
    exact mul_le_mul (by linarith [abs_sub (x 3) z, coord4 x 3]) (coord4 x 0)
      (abs_nonneg _) (by positivity)
  · change |-x 0*x 2| ≤ _
    rw [abs_mul,abs_neg,mul_comm]
    exact mul_le_mul (by linarith [coord4 x 2]) (coord4 x 0) (abs_nonneg _) (by positivity)

theorem poly_lip (x y : V4) (z w : ℝ) (hx : ‖x‖ ≤ tube) (hy : ‖y‖ ≤ tube)
    (hz : |z| ≤ shot) (_hw : |w| ≤ shot) :
    ‖reaction x z - reaction y w‖ ≤ (5*tube+shot)*‖x-y‖+‖y‖*|z-w| := by
  have hb := tube_pos
  have hr := shot_pos
  apply (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ (5*tube+shot)*‖x-y‖+‖y‖*|z-w|)).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  fin_cases i
  · change |(0:ℝ)-0| ≤ _
    simp only [sub_self,abs_zero]
    positivity
  · apply (cubic_lip ((coord4 x 0).trans hx) ((coord4 y 0).trans hy)).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul (by linarith) (coord4_sub x y 0) (abs_nonneg _) (by positivity)
  · change |x 0*(x 3-z)-y 0*(y 3-w)| ≤ _
    rw [show x 0*(x 3-z)-y 0*(y 3-w) =
      (x 0-y 0)*(x 3-z)+y 0*(x 3-y 3)-y 0*(z-w) by ring]
    apply (abs_sub _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      have h1 : |x 3-z| ≤ tube+shot := by linarith [abs_sub (x 3) z,coord4 x 3]
      have h2 := mul_le_mul (coord4_sub x y 0) h1 (abs_nonneg _) (norm_nonneg _)
      have h3 := mul_le_mul ((coord4 y 0).trans hy) (coord4_sub x y 3)
        (abs_nonneg _) hb.le
      linarith only [h2,h3,mul_nonneg hb.le (norm_nonneg (x-y))]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (coord4 y 0) (abs_nonneg _)
  · change |-x 0*x 2- -y 0*y 2| ≤ _
    rw [show -x 0*x 2- -y 0*y 2 =
      -(x 0-y 0)*x 2-y 0*(x 2-y 2) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_mul]
    have h2 := mul_le_mul (coord4_sub x y 0) ((coord4 x 2).trans hx)
      (abs_nonneg _) (norm_nonneg _)
    have h3 := mul_le_mul ((coord4 y 0).trans hy) (coord4_sub x y 2)
      (abs_nonneg _) hb.le
    linarith only [h2,h3,mul_nonneg hb.le (norm_nonneg (x-y)),
      mul_nonneg hr.le (norm_nonneg (x-y)),mul_nonneg (norm_nonneg y) (abs_nonneg (z-w))]

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.poly_bound
#print axioms LengthGrowth.RotatingFront.Short.poly_lip

import SolitonClassification.ArcData

noncomputable section
open Set Real
namespace ClosedSimilarity.BernAdj

/-- The adjoint test is sin x times this polynomial in cos x. -/
def h (x : ℝ) : ℝ := (3 * cos x + 2)^2 * (5 - 2 * cos x + cos x ^ 2)

/-- The coefficient multiplying the first turning-angle derivative. -/
def B (x : ℝ) : ℝ :=
  3/2 * (52 + 40 * cos x - 96 * cos x ^ 2 - 53/2 * cos x ^ 3 +
    21 * cos x ^ 4 - 81/2 * cos x ^ 5)

def C (x : ℝ) : ℝ :=
  sin x * (40 - 192 * cos x - 159/2 * cos x ^ 2 + 84 * cos x ^ 3 -
    405/2 * cos x ^ 4)

/-- Sixteen times the formal adjoint applied to the test. -/
def R (x : ℝ) : ℝ :=
  360 + 56 * cos x + 5400 * cos x ^ 2 - 10143 * cos x ^ 3 -
    4170 * cos x ^ 4 + 13797 * cos x ^ 5

/-- The boundary expression uses total division at the initial point. -/
def flux (A : ArcData) (s : ℝ) : ℝ :=
  9/4 * h (A.x s) * sin (A.x s) * A.y s / A.k s +
    B (A.x s) * A.z s + C (A.x s) * A.d s

theorem h_continuous : Continuous h := by unfold h; fun_prop
theorem B_continuous : Continuous B := by unfold B; fun_prop
theorem C_continuous : Continuous C := by unfold C; fun_prop

theorem h_nonneg (x : ℝ) : 0 ≤ h x := by
  unfold h
  exact mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (cos x - 1)])

theorem h_zero (x : ℝ) (he : cos x = -(2:ℝ)/3) : h x = 0 := by
  rw [h, he]
  norm_num

theorem B_zero (x : ℝ) (he : cos x = -(2:ℝ)/3) : B x = 0 := by
  rw [B, he]
  norm_num

theorem C_nonneg (x : ℝ) (he : cos x = -(2:ℝ)/3) (hs : 0 ≤ sin x) : 0 ≤ C x := by
  rw [C, he]
  exact mul_nonneg hs (by norm_num)

set_option maxHeartbeats 700000 in
theorem R_pos (x : ℝ) (hlo : -(2:ℝ)/3 ≤ cos x) : 0 < R x := by
  unfold R
  set y := cos x
  rcases le_total y 0 with hy | hy
  · have h2 : y^2 ≤ 4/9 := by nlinarith
    have h1 : 0 < 360 + 56 * y := by linarith
    have h3 : 0 ≤ 5400 - 4170 * y^2 := by linarith
    have h4 : 0 ≤ 10143 - 13797 * y^2 := by linarith
    have h5 := mul_nonneg (sq_nonneg y) h3
    have h6 := mul_nonneg (pow_nonneg (neg_nonneg.mpr hy) 3) h4
    linarith only [h1, h5, h6]
  rcases le_total y (1/2) with hu | hu
  · have h2 : y^2 ≤ 1/4 := by nlinarith
    have h4 : y^4 ≤ 1/16 := by nlinarith [sq_nonneg y]
    have h3 := mul_nonneg (sq_nonneg y) (show 0 ≤ 5400 - 10143 * y by linarith)
    linarith only [h4, h3, hy, pow_nonneg hy 5]
  · have hz : 0 ≤ 2*y - 1 := by linarith
    have he :
        360 + 56*y + 5400*y^2 - 10143*y^3 - 4170*y^4 + 13797*y^5 =
        (20501 + 1205*(2*y-1) + 9414*(2*y-1)^2 + 64038*(2*y-1)^3 +
          60645*(2*y-1)^4 + 13797*(2*y-1)^5) / 32 := by ring
    rw [he]
    positivity

end ClosedSimilarity.BernAdj

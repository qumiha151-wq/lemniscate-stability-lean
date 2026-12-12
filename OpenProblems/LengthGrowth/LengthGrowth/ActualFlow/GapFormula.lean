import LengthGrowth.ActualFlow.ScaleKernel
import LengthGrowth.ActualFlow.ScaleMain

/-! Separating the constant-coefficient and localized terms of the
affine linearization. The kernel includes the Jacobian of the dilation. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def row (a : Profile) (j : ℕ) (x : ℝ) :=
  if j = 0 then c₀ (profileState a x)
  else if j = 1 then c₁ (profileState a x)
  else c₂ (profileState a x)

def scaledRow (a : Profile) (L b x : ℝ) (j : ℕ) :=
  (stretch L b)⁻¹ ^ j * row a j (stretch L b * x)

def lowerAction (d : ℕ → ℝ) (J v : ℝ → ℝ) (x : ℝ) :=
  d 2 * iteratedDeriv 2 v x + d 1 * deriv v x + d 0 * v x +
    ∫ r in (0:ℝ)..x, J r * v r

def scaledLower (a : Profile) (L b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  lowerAction (scaledRow a L b x) (dilatedKernel a L b x) v x

def cutLower (a : Profile) (L : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  lowerAction (fun j => core L x * row a j x) (fun r => core L x * smoothKernel a x r) v x

def highChange (a : Profile) (L b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  let n := (stretch L b)⁻¹
  ( -(n ^ 4 - 1) * iteratedDeriv 4 v x -
    5/2 * (n ^ 2 - 1) * iteratedDeriv 2 v x - a.w * (n - 1) * deriv v x)

variable {a : Profile} {L b x : ℝ} {v : ℝ → ℝ}

theorem lower_exact (h : Matching.Front a) (v : ℝ → ℝ) (hx : 0 ≤ x) :
    linearized a.k v x - farOperator a.w v x =
      lowerAction (fun j => row a j x) (smoothKernel a x) v x := by
  rw [h.localized.formula v x hx,kernel_action _ _ hx]
  unfold lowerAction smoothKernel
  simp only [row,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,
    one_ne_zero,if_false,if_true,iteratedDeriv_succ,iteratedDeriv_zero]
  simp_rw [mul_assoc (-2 * deriv a.k x)]
  rw [intervalIntegral.integral_const_mul]

theorem cut_exact (h : Matching.Front a) (v : ℝ → ℝ) (L : ℝ) (hx : 0 ≤ x) :
    core L x * (linearized a.k v x - farOperator a.w v x) = cutLower a L v x := by
  rw [lower_exact h v hx,cutLower,lowerAction,lowerAction]
  simp_rw [mul_assoc (core L x)]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem scaled_exact (h : Matching.Front a) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (hv : ContDiff ℝ 4 v) (hx : 0 ≤ x) :
    let m := stretch L b
    linearized a.k (physical m v) (m*x) - farOperator a.w (physical m v) (m*x) =
      scaledLower a L b v x := by
  have hm := stretch_pos hL hb
  have h₁ := physical_deriv hm hv 1 (by decide) x
  simp only [iteratedDeriv_one,pow_one] at h₁
  dsimp only
  rw [lower_exact h _ (mul_nonneg hm.le hx),lowerAction,scaledLower,lowerAction,
    scaled_integral (stretch L b) x,physical_deriv hm hv 2 (by decide),h₁]
  simp only [physical,mul_div_cancel_left₀ _ hm.ne',scaledRow,dilatedKernel,pow_zero,pow_one]
  simp_rw [mul_assoc (stretch L b)]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem gap_formula (h : Matching.Front a) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (hv : ContDiff ℝ 4 v) (hx : 0 ≤ x) :
    scaleGap a L b v x = highChange a L b v x + (scaledLower a L b v x - cutLower a L v x) := by
  unfold scaleGap referenceOp highChange
  rw [cut_exact h v L hx,← scaled_exact h hL hb hv hx]
  have e := far_scaled (stretch_pos hL hb) hv a.w x
  dsimp only
  linarith only [e]


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.gap_formula

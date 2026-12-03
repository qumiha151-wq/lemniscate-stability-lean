import SolitonClassification.InflectionPitchWindow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory
namespace ClosedSimilarity.ExcursionWindow

def H (x : ℝ) := x^3-(x+1)/2
def potential (x : ℝ) := (x-1)^2*(x+3/4)
def cost (x e : ℝ) := e^2+(x-1)^2*max (x+3/4) 0

theorem lower_acceleration (x : ℝ) (hx : -1 ≤ x) : -H x ≤ 1 := by
  have : 0 ≤ (x+1)*((x-1/2)^2+1/4) := mul_nonneg (by linarith) (by positivity)
  unfold H
  linarith only [show 1+(x^3-(x+1)/2)=(x+1)*((x-1/2)^2+1/4) by ring, this]

theorem forcing_on_low_band {x : ℝ} (hx : x ≤ -1/2) : H x ≤ -3/8 := by
  have h := mul_nonpos_of_nonpos_of_nonneg (show x+1/2 ≤ 0 by linarith)
    (show 0 ≤ x^2-x/2-1/4 by nlinarith [sq_nonneg x])
  unfold H
  linarith only [h, show (x+1/2)*(x^2-x/2-1/4)=x^3-(x+1)/2+3/8 by ring]

theorem low_band_displacement {x e : ℝ} (lo : -751/1000 ≤ x) (hi : x ≤ -1/2) :
    |x+3/4| ≤ (4/9)*cost x e + 1/1000 := by
  unfold cost
  have z : 0 ≤ (x-1)^2 := sq_nonneg _
  by_cases h : 0 ≤ x+3/4
  · rw [abs_of_nonneg h, max_eq_left h]
    have m : 9/4 ≤ (x-1)^2 := by nlinarith [sq_nonneg (x+1/2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr m) h,sq_nonneg e]
  · rw [abs_of_neg (lt_of_not_ge h),max_eq_right (le_of_not_ge h)]
    nlinarith [sq_nonneg e]

/-- Constants in the slope estimate following Taylor's formula at ±1/16. -/
theorem launch_slope_budget : (16:ℝ)/1000+1/(32*(7/5))+(9/100)*(1/4)*(3/5)/(7/5)<6/125 := by
  norm_num

theorem central_height_budget : (-3:ℝ)/4+(7/10)*(6/125)+(7/10)^2/(2*(7/5))+
    (9/100)*(7/10)*(3/5)/(7/5)< -1/2 := by norm_num

/-- The test with the quartic cutoff, after both integrations by parts. -/
theorem cutoff_budget {α R I : ℝ} (alpha : α ≤ 3/2)
    (root : R^2 ≤ 2*(7/10)/125)
    (near : I ≤ (4/9)/125+2*(7/10)/1000) (pos : 0 ≤ I) :
    R+8*α/(7/10)^2*I < (3/8)*(16*(7/10)/15) := by
  have hr : R<3/25 := by nlinarith [sq_nonneg (R-3/25)]
  have ha : 8*α/(7/10)^2 ≤ 12/(7/10)^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hb:=mul_le_mul_of_nonneg_right ha pos
  norm_num at hb near ⊢
  linarith

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, f s

private theorem primitive_deriv {f : ℝ → ℝ} (cf : Continuous f) (s : ℝ) :
    HasDerivAt (primitive f) (f s) s := (cf.integral_hasStrictDerivAt 0 s).hasDerivAt

def correction (A : ℝ → ℝ) (s : ℝ) :=
  (primitive (primitive A) (s+1)-primitive (primitive A) (s-1))/2-primitive A s

theorem correction_deriv {A : ℝ → ℝ} (ca : Continuous A) (s : ℝ) :
    HasDerivAt (correction A) ((∫ t in s-1..s+1, A t)/2-A s) s := by
  have ci : Continuous (primitive A) :=
    continuous_iff_continuousAt.mpr fun t => (primitive_deriv ca t).continuousAt
  have plus := (primitive_deriv ci (s+1)).comp s ((hasDerivAt_id s).add_const 1)
  have minus := (primitive_deriv ci (s-1)).comp s ((hasDerivAt_id s).sub_const 1)
  apply (((plus.sub minus).div_const 2).sub (primitive_deriv ca s)).congr_deriv
  simp only [mul_one]
  unfold primitive
  rw [intervalIntegral.integral_interval_sub_left (ca.intervalIntegrable ..) (ca.intervalIntegrable ..)]

theorem corrected_derivative {x e G : ℝ → ℝ} (cx : Continuous x) (ce : Continuous e)
    (bound : ∀s, -751/1000 ≤ x s)
    (identity : ∀s, HasDerivAt G ((e s)^2+potential (x s)) s)
    (window : ∀s, x s < -3/4 → 1/125 < ∫ t in s-1..s+1, cost (x t) (e t))
    (s : ℝ) :
    cost (x s) (e s)/5 ≤ deriv (fun r => G r+(4/5)*correction (fun t=>cost (x t) (e t)) r) s := by
  let A := fun t=>cost (x t) (e t)
  have ca : Continuous A := by dsimp [A,cost]; fun_prop
  have d := ((identity s).add ((correction_deriv ca s).const_mul (4/5))).deriv
  change _ ≤ deriv (G + fun r => (4/5)*correction A r) s
  rw [d]
  have cnn : 0 ≤ ∫ t in s-1..s+1, A t :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun t=>by dsimp [A,cost]; positivity)
  by_cases h : x s < -3/4
  · have hh := window s h
    change 1/125 < ∫ t in s-1..s+1, A t at hh
    have k : 0 ≤ x s+751/1000 := by linarith [bound s]
    have sq : (x s-1)^2 ≤ (1751/1000)^2 := by
      apply sq_le_sq' <;> linarith [bound s]
    have loss := mul_nonneg (show 0≤(x s-1)^2 by positivity) k
    have ae : A s=(e s)^2 := by simp [A,cost,max_eq_right (show x s+3/4≤0 by linarith)]
    change A s/5 ≤ _
    rw [ae]
    unfold potential
    linarith only [hh,loss,sq]
  · have ae : A s=(e s)^2+potential (x s) := by
      simp [A,cost,potential,max_eq_left (show 0≤x s+3/4 by linarith)]
    change A s/5 ≤ _
    rw [ae]
    linarith

end ClosedSimilarity.ExcursionWindow
#print axioms ClosedSimilarity.ExcursionWindow.corrected_derivative

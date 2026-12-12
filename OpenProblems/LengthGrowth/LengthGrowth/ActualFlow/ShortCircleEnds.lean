import LengthGrowth.ActualFlow.ShortCurve
import Mathlib.Analysis.Calculus.MeanValue

/-! Explicit circle estimates for both ends of a rotating front. -/
noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront.Profile
open Tail

variable (a : Profile)

private theorem scale_min :
    (1:ℝ)/2 ≤ ‖(1:ℂ)/2 - (a.w:ℂ)*Complex.I‖ := by
  calc
    _ = |((1:ℂ)/2 - (a.w:ℂ)*Complex.I).re| := by norm_num [Complex.div_re]
    _ ≤ _ := Complex.abs_re_le_norm _

private theorem circle_identity (s : ℝ) :
    ((1:ℂ)/2 - (a.w:ℂ)*Complex.I) * (a.place s + Complex.I * a.direction s) =
      (((a.G s + a.w:ℝ):ℂ) - ((a.F s - 1/2:ℝ):ℂ) * Complex.I) * a.direction s := by
  rw [mul_add, a.place_eq, ← mul_assoc, ← add_mul]
  push_cast
  congr 1
  linear_combination -(a.w:ℂ) * Complex.I_sq

/-- At the positive end the radius vector is asymptotic to the right normal. -/
theorem circle_right (h : Matching.Front a) {s : ℝ} (hs : 112 ≤ s) :
    ‖a.place s + Complex.I * a.direction s‖ ≤ (8/10^10) * Real.exp (-(s-112)/8) := by
  have hG : |a.G s + a.w| ≤ (2/10^10)*Real.exp (-(s-112)/8) :=
    (coord4 _ 3).trans (h.decay s hs)
  have hF : |a.F s - 1/2| ≤ (2/10^10)*Real.exp (-(s-112)/8) :=
    (coord4 _ 2).trans (h.decay s hs)
  have b := mul_le_mul_of_nonneg_right a.scale_min
    (norm_nonneg (a.place s + Complex.I * a.direction s))
  rw [← norm_mul, a.circle_identity, norm_mul, a.direction_norm, mul_one] at b
  have e := b.trans (norm_sub_le _ _)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at e
  linarith only [e,hG,hF]

/-- The reflected end is asymptotic to the left normal. -/
theorem circle_left (h : Matching.Front a) {s : ℝ} (hs : s ≤ -112) :
    ‖a.place s - Complex.I * a.direction s‖ ≤ (8/10^10) * Real.exp ((s+112)/8) := by
  have b := a.circle_right h (s := -s) (by linarith)
  rw [a.direction_neg h, a.place_neg h,
    show -a.place s + Complex.I * a.direction s =
      -(a.place s - Complex.I * a.direction s) by ring, norm_neg,
    show -(-s-112) = s+112 by ring] at b
  exact b

theorem circle_radial (h : Matching.Front a) {s : ℝ} (hs : 112 ≤ s) :
    |‖a.place s‖ - 1| ≤ (8/10^10) * Real.exp (-(s-112)/8) := by
  refine le_trans ?_ (a.circle_right h hs)
  simpa only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_I, a.direction_norm, one_mul]
    using abs_norm_sub_norm_le (a.place s) (-(Complex.I * a.direction s))

/-- The speed is one everywhere, including the middle arc. -/
theorem place_dist_le (s t : ℝ) : ‖a.place s - a.place t‖ ≤ |s-t| := by
  have c := Convex.norm_image_sub_le_of_norm_deriv_le (f := a.place) (C := 1)
    (fun x _ => (a.place_deriv x).differentiableAt)
    (fun x _ => by rw [(a.place_deriv x).deriv, a.direction_norm])
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ t) (Set.mem_univ s)
  simpa only [one_mul, Real.norm_eq_abs] using c

theorem place_norm_le (h : Matching.Front a) (s : ℝ) : ‖a.place s‖ ≤ 112 := by
  rcases le_total |s| 112 with hsmall | hlarge
  · have b := a.place_dist_le s 0
    rw [a.place_zero h, sub_zero, sub_zero] at b
    exact b.trans hsmall
  have eq : ‖a.place |s|‖ = ‖a.place s‖ := by
    rcases le_total 0 s with hs|hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, a.place_neg h, norm_neg]
  have e := (abs_le.mp (a.circle_radial h hlarge)).2
  rw [eq] at e
  have ex : Real.exp (-(|s|-112)/8) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  linarith only [e,ex]

theorem place_bounded (h : Matching.Front a) : ∃ C : ℝ, ∀ s, ‖a.place s‖ ≤ C :=
  ⟨112, a.place_norm_le h⟩

private theorem tails_tendsto :
    Tendsto (fun s : ℝ => 8/10^10 * Real.exp (-(s-112)/8)) atTop (𝓝 0) := by
  have shift : Tendsto (fun s : ℝ => s-112) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-112:ℝ) tendsto_id
  have arg : Tendsto (fun s : ℝ => -(s-112)/8) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp (shift.atTop_div_const (by norm_num))
  simpa only [mul_zero,Function.comp_def] using
    (Real.tendsto_exp_atBot.comp arg).const_mul (8/10^10:ℝ)

theorem place_norm_tendsto_atTop (h : Matching.Front a) :
    Tendsto (fun s => ‖a.place s‖) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' _ _ tails_tendsto
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop (112:ℝ)] with s hs
  rw [Real.norm_eq_abs]
  exact a.circle_radial h hs

theorem place_norm_tendsto_atBot (h : Matching.Front a) :
    Tendsto (fun s => ‖a.place s‖) atBot (𝓝 1) := by
  simpa only [Function.comp_def, a.place_neg h, norm_neg] using
    (a.place_norm_tendsto_atTop h).comp tendsto_neg_atBot_atTop

end LengthGrowth.RotatingFront.Profile

#print axioms LengthGrowth.RotatingFront.Profile.circle_right
#print axioms LengthGrowth.RotatingFront.Profile.circle_left
#print axioms LengthGrowth.RotatingFront.Profile.place_norm_le
#print axioms LengthGrowth.RotatingFront.Profile.place_bounded
#print axioms LengthGrowth.RotatingFront.Profile.place_norm_tendsto_atTop
#print axioms LengthGrowth.RotatingFront.Profile.place_norm_tendsto_atBot

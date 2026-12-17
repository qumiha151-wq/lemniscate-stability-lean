import LengthGrowth.Winding.Force
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
variable {a : Profile}

theorem norm_field (a : Profile) (s : ℝ) :
    |a.F s| ≤ ‖factor a‖ * ‖a.place s‖ := by
  have e := congrArg norm (a.place_eq s)
  rw [norm_mul,norm_mul,a.direction_norm,mul_one] at e
  rw [factor,e]
  simpa using (Complex.abs_im_le_norm ((a.G s:ℂ) - (a.F s:ℂ)*Complex.I))

theorem force_le (ha : Matching.Front a) {s : ℝ} (hs : 0 ≤ s) :
    |a.F s| ≤ 9/16*s := by
  have h : ‖factor a‖ ≤ 9/16 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [factor]
    nlinarith [ha.freq.1,ha.freq.2]
  have d := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (a.place_deriv x).hasDerivWithinAt)
    (C := 1) (fun x _ => (a.direction_norm x).le)
    (mem_univ 0) (mem_univ s)
  rw [a.place_zero ha,sub_zero,one_mul,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs] at d
  exact (norm_field a s).trans (mul_le_mul h d (norm_nonneg _) (by norm_num))

/-- Scalar derivative comparison, including both endpoints. -/
theorem increasing {u v : ℝ} {f d : ℝ → ℝ} (h : u ≤ v)
    (hd : ∀ x ∈ Icc u v, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ Icc u v, 0 ≤ d x) : f u ≤ f v := by
  have hh : MonotoneOn f (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h₀ := interior_subset hx
      rw [(hd x h₀).deriv]
      exact hp x h₀
  exact hh (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

def oscillator (a : Profile) (s : ℝ) := (a.p s)^2 + (a.k s)^4/4
def envelope (s : ℝ) := 12/5 + 9/32*s^2
theorem envelope_pos (s : ℝ) : 0 < envelope s := by unfold envelope; positivity

theorem oscillator_d (a : Profile) (s : ℝ) :
    HasDerivAt (oscillator a) (2*a.p s*a.F s) s := by
  apply (((a.dp s).pow 2).add (((a.dk s).pow 4).div_const 4)).congr_deriv
  ring

theorem envelope_d (s : ℝ) : HasDerivAt envelope (9/16*s) s := by
  apply ((((hasDerivAt_id' s).pow 2).const_mul (9/32)).const_add (12/5)).congr_deriv
  ring

/-- The quotient trick never divides by the energy or the curvature. -/
theorem slope_bound (ha : Matching.Front a) {s : ℝ} (hs : 0 ≤ s) :
    |a.p s| ≤ envelope s := by
  have h : envelope 0 - oscillator a 0 / envelope 0 ≤ envelope s - oscillator a s / envelope s := by
    apply increasing (f := fun x => envelope x - oscillator a x / envelope x) hs
      (d := fun x => 9/16*x -
        (2*a.p x*a.F x * envelope x - oscillator a x*(9/16*x))/(envelope x)^2)
      (fun x _ => (envelope_d x).sub ((oscillator_d a x).div (envelope_d x)
        (envelope_pos x).ne'))
    intro x hx
    rw [sub_nonneg,div_le_iff₀ (sq_pos_of_pos (envelope_pos x))]
    have h₁ : 2*a.p x*a.F x * envelope x ≤
        2*|a.p x| *(9/16*x)*envelope x := by
      apply mul_le_mul_of_nonneg_right _ (envelope_pos x).le
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (force_le ha hx.1) (by positivity)
    unfold oscillator
    nlinarith only [h₁, mul_nonneg hx.1 (sq_nonneg (|a.p x|-envelope x)),
      mul_nonneg hx.1 (show 0 ≤ (a.k x)^4 by positivity),
      congrArg (fun t : ℝ => x*t) (sq_abs (a.p x))]
  have h0 : 0 ≤ envelope 0 - oscillator a 0 / envelope 0 := by
    norm_num [oscillator,envelope,ha.origin.1]
    nlinarith [ha.slope.1,ha.slope.2]
  have h2 := (div_le_iff₀ (envelope_pos s)).mp (sub_nonneg.mp (h0.trans h))
  unfold oscillator at h2
  exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [show 0 ≤ (a.k s)^4 by positivity])
    (envelope_pos s).le

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.force_le
#print axioms LengthGrowth.Winding.oscillator_d
#print axioms LengthGrowth.Winding.slope_bound

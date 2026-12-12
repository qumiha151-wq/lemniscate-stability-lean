import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponentially decaying pointwise bound gives a weighted space-time
estimate on an interval whose right endpoint moves at speed at most one. -/

open MeasureTheory Set

noncomputable section

namespace LengthGrowth.RotatingFront.Corrector

def energy (F : ℝ → ℝ → ℝ) (R ω η : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ∫ x in (0 : ℝ)..(R + ω * t), (Real.exp (η * t) * F t x) ^ 2

private theorem envelope {R ω η B t : ℝ} (hR : 1 ≤ R) (hu : ω ≤ 1)
    (hη : η ≤ 1 / 8) (ht : 0 ≤ t) :
    (Real.exp (η * t) * (Real.exp (-t / 2) * B)) ^ 2 * (R + ω * t) ≤
      4 * R * B ^ 2 * Real.exp ((-1 / 2) * t) := by
  have hR' : 0 ≤ R := le_trans zero_le_one hR
  have hl : R + ω * t ≤ 4 * R * Real.exp (t / 4) := by
    have he := Real.add_one_le_exp (t / 4)
    have hωt := mul_le_mul_of_nonneg_right hu ht
    have hRt := mul_le_mul_of_nonneg_right hR ht
    linarith [mul_le_mul_of_nonneg_left he hR']
  calc
    _ ≤ (Real.exp (η * t) * (Real.exp (-t / 2) * B)) ^ 2 *
          (4 * R * Real.exp (t / 4)) :=
      mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    _ = 4 * R * B ^ 2 * Real.exp (η * t + (-t / 2) + (η * t + (-t / 2)) + t / 4) := by
      simp only [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hη ht]

theorem energy_bound {F : ℝ → ℝ → ℝ} {R ω η B : ℝ}
    (hF : Continuous (Function.uncurry F)) (hR : 1 ≤ R) (hω : 0 ≤ ω)
    (hu : ω ≤ 1) (hη : η ≤ 1 / 8)
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |F t x| ≤ Real.exp (-t / 2) * B) :
    IntegrableOn (fun t => ∫ x in (0 : ℝ)..(R + ω * t),
      (Real.exp (η * t) * F t x) ^ 2) (Ioi 0) ∧ energy F R ω η ≤ 8 * R * B ^ 2 := by
  let G (t x : ℝ) := (Real.exp (η * t) * F t x) ^ 2
  let q (t : ℝ) := ∫ x in (0 : ℝ)..(R + ω * t), G t x
  have hG : Continuous (Function.uncurry G) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hF).pow 2
  have hq : Continuous q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG
      (continuous_const.add (continuous_const.mul continuous_id))
  have hneg : (-1 / 2 : ℝ) < 0 := by norm_num
  have hi : Integrable (fun t => 4 * R * B ^ 2 * Real.exp ((-1 / 2) * t))
      (volume.restrict (Ioi 0)) := (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  have hmaj : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖q t‖ ≤ 4 * R * B ^ 2 * Real.exp ((-1 / 2) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    have hl : 0 ≤ R + ω * t := add_nonneg (zero_le_one.trans hR) (mul_nonneg hω ht')
    have hg (x : ℝ) : ‖G t x‖ ≤ (Real.exp (η * t) * (Real.exp (-t / 2) * B)) ^ 2 := by
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hb t ht' x) (Real.exp_pos _).le) 2
    have hi' : ‖q t‖ ≤ (Real.exp (η * t) * (Real.exp (-t / 2) * B)) ^ 2 *
        |(R + ω * t) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hg x)
    rw [sub_zero, abs_of_nonneg hl] at hi'
    exact hi'.trans (envelope hR hu hη ht')
  have hqi := hi.mono' hq.aestronglyMeasurable hmaj
  refine ⟨hqi, ?_⟩
  unfold energy
  apply (integral_mono_ae hqi hi (hmaj.mono fun t h => (le_abs_self (q t)).trans h)).trans
  rw [integral_const_mul, integral_exp_mul_Ioi hneg]
  simp only [mul_zero, Real.exp_zero]
  exact le_of_eq (by ring)

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.energy_bound


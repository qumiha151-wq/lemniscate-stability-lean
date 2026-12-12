import LengthGrowth.ActualFlow.ModeGreen
import LengthGrowth.ActualFlow.ModeBessel

/-! Weighted square summability on almost every time slice of a unit
flow. The bounds are uniform over all finite subsets of the modes. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

variable {J : Fin 5 → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}
    {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

/-- Positive frequencies for a Dirichlet condition at zero and a
Neumann condition at one. -/
def mode_freq (i : ℕ) : ℝ := ((i:ℝ)+1/2)*Real.pi

theorem mode_freq_ge (i : ℕ) : 1 ≤ mode_freq i := by
  unfold mode_freq
  have h : 0 ≤ (i:ℝ)*Real.pi := by positivity
  linarith [Real.two_le_pi]

theorem mode_freq_cos (i : ℕ) : Real.cos (mode_freq i) = 0 := by
  rw [show mode_freq i = (i:ℝ)*Real.pi + Real.pi/2 by unfold mode_freq; ring,
    Real.cos_add_pi_div_two,Real.sin_nat_mul_pi,neg_zero]

theorem mode_freq_injective : Function.Injective mode_freq := by
  intro i j h
  unfold mode_freq at h
  have he := add_right_cancel (mul_right_cancel₀ Real.pi_pos.ne' h)
  exact_mod_cast he

private theorem mode_weight_finite {u f : ℝ → ℝ} (hf : MemLp f 2 (endMeasure 1))
    (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i) (hc : ∀ i, Real.cos (ξ i) = 0)
    (hin : Function.Injective ξ) (n : ℕ)
    (hjet : ∀ i, (modePair f (fun z => Real.sin (ξ i*z)))^2 =
      ((ξ i)^n * modePair u (fun z => Real.sin (ξ i*z)))^2) (I : Finset ℕ) :
    ∑ i ∈ I, (1+(ξ i)^2)^n * (modePair u (fun z => Real.sin (ξ i*z)))^2 ≤
      2^n * ((endNorm 1 f)^2 / 2) := by
  have hb := mode_bessel_sin I ξ (fun i _ => zero_lt_one.trans_le (hx i))
    (fun i _ => hc i) hin.injOn hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^n))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp : 1 + (ξ i)^2 ≤ 2 * (ξ i)^2 := by
    linarith [one_le_pow₀ (hx i) (n := 2)]
  rw [hjet i,mul_pow _ _ 2,← mul_assoc,← pow_mul (ξ i),Nat.mul_comm n 2,pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp n) (sq_nonneg _)

theorem ReadSlice.mode_two_weight (h : ReadSlice 1 J)
    (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i) (hc : ∀ i, Real.cos (ξ i) = 0)
    (hin : Function.Injective ξ) (I : Finset ℕ) :
    ∑ i ∈ I, (1+(ξ i)^2)^2 * (modePair (J 0) (fun z => Real.sin (ξ i*z)))^2 ≤
      2^2 * ((endNorm 1 (J 2))^2 / 2) := by
  refine mode_weight_finite (read_mem h.c₂ 1) ξ hx hc hin 2 ?_ I
  intro i
  unfold modePair
  rw [h.mode_two (hc i),neg_mul,neg_sq]

theorem ReadSlice.mode_four_weight (h : ReadSlice 1 J)
    (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i) (hc : ∀ i, Real.cos (ξ i) = 0)
    (hin : Function.Injective ξ) (I : Finset ℕ) :
    ∑ i ∈ I, (1+(ξ i)^2)^4 * (modePair (J 0) (fun z => Real.sin (ξ i*z)))^2 ≤
      2^4 * ((endNorm 1 (J 4))^2 / 2) := by
  refine mode_weight_finite h.mem ξ hx hc hin 4 ?_ I
  intro i
  unfold modePair
  rw [h.mode_four (hc i)]

theorem UnitFlow.mode_initial (h : UnitFlow R ω l W Q)
    (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i) (hc : ∀ i, Real.cos (ξ i) = 0)
    (hin : Function.Injective ξ) :
    ∀ᵐ t ∂half, Summable (fun i => (1+(ξ i)^2)^2 *
      (modePair (W t 0) (fun z => Real.sin (ξ i*z)))^2) := by
  filter_upwards [h.weak.space] with t ht
  rw [show lengthAt 1 0 t = 1 by simp [lengthAt]] at ht
  exact summable_of_sum_le (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (ht.mode_two_weight ξ hx hc hin)

theorem UnitFlow.mode_initial_four (h : UnitFlow R ω l W Q)
    (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i) (hc : ∀ i, Real.cos (ξ i) = 0)
    (hin : Function.Injective ξ) :
    ∀ᵐ t ∂half, Summable (fun i => (1+(ξ i)^2)^4 *
      (modePair (W t 0) (fun z => Real.sin (ξ i*z)))^2) := by
  filter_upwards [h.weak.space] with t ht
  rw [show lengthAt 1 0 t = 1 by simp [lengthAt]] at ht
  exact summable_of_sum_le (fun i => mul_nonneg (by positivity) (sq_nonneg _))
    (ht.mode_four_weight ξ hx hc hin)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_freq_ge
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_freq_cos
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_freq_injective
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.mode_two_weight
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.mode_four_weight
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_initial
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_initial_four

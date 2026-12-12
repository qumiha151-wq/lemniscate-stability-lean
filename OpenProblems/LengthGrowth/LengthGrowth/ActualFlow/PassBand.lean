import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-band energy estimate for a time-dependent fourth-order heat
operator. The indices can distinguish sine and cosine at the same frequency.
No time derivative or upper bound on the principal coefficient is needed. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 600000

variable {ι : Type*} (I : Finset ι) (ξ : ι → ℝ) (u f : ι → ℝ → ℝ)
    {s T α : ℝ} {q : ℝ → ℝ}

def bandEnergy (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, (1 + (ξ i)^2)^n * (u i t)^2

theorem band_nonneg (n : ℕ) (t : ℝ) : 0 ≤ bandEnergy I ξ u n t :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem band_ac (hu : ∀ i ∈ I, AbsolutelyContinuousOnInterval (u i) s T)
    (n : ℕ) : AbsolutelyContinuousOnInterval (bandEnergy I ξ u n) s T := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show bandEnergy (∅ : Finset ι) ξ u n = fun _ => 0 by
      funext t; simp only [bandEnergy, Finset.sum_empty]]
    have hl : LipschitzOnWith 0 (fun _ : ℝ => (0:ℝ)) (uIcc s T) :=
      (LipschitzWith.const _).lipschitzOnWith
    exact hl.absolutelyContinuousOnInterval
  | @insert i I hi ih =>
    have hm := hu i (Finset.mem_insert_self _ _)
    have hj := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    rw [show bandEnergy (insert i I) ξ u n =
        (fun t => (1+(ξ i)^2)^n * (u i * u i) t) + bandEnergy I ξ u n by
          funext t; simp only [Pi.add_apply,Pi.mul_apply,bandEnergy,Finset.sum_insert hi,sq]]
    exact ((hm.mul hm).const_mul _).add hj

theorem band_integrable (hf : ∀ i ∈ I, IntervalIntegrable (fun t => (f i t)^2) volume s T)
    (n : ℕ) : IntervalIntegrable (bandEnergy I ξ f n) volume s T := by
  have hi := IntervalIntegrable.sum I (f := fun i t => (1+(ξ i)^2)^n * (f i t)^2)
    (fun i h => (hf i h).const_mul _)
  rw [show bandEnergy I ξ f n = ∑ i ∈ I, fun t => (1+(ξ i)^2)^n * (f i t)^2 by
    funext t; rw [Finset.sum_apply]; rfl]
  exact hi

theorem band_mode {α a x y g : ℝ} (hα : 0 < α) (ha : α ≤ a) (hx : 1 ≤ x^2)
    (n : ℕ) :
    (1+x^2)^(n+2) * (2*y*(g-a*x^4*y)) +
      α/4 * ((1+x^2)^(n+4)*y^2) ≤ 4/α * ((1+x^2)^n*g^2) := by
  let r := 1+x^2
  have h : α/4 * r^2 ≤ a*x^4 := by
    have hr : r^2 ≤ (2*x^2)^2 :=
      pow_le_pow_left₀ (by unfold r; positivity) (by unfold r; linarith) 2
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ α/4)).trans
      ((le_of_eq (by ring : α/4 * (2*x^2)^2 = α*x^4)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity)))
  have hb : r^2 * (2*y*(g-a*x^4*y)) + α/4 * (r^4*y^2) ≤ 4/α * g^2 := by
    apply (mul_le_mul_iff_right₀ hα).mp
    rw [← mul_assoc α (4/α),mul_div_cancel₀ _ hα.ne']
    linarith only [sq_nonneg (2*g-α/2*r^2*y),
      mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 2*α*r^2*y^2)]
  have he := mul_le_mul_of_nonneg_left hb (by unfold r; positivity : 0 ≤ r^n)
  unfold r at he
  rw [pow_add, pow_add]
  linarith only [he]

theorem band_derivative (hα : 0 < α) (hξ : ∀ i ∈ I, 1 ≤ (ξ i)^2)
    (hq : ∀ᵐ t ∂volume.restrict (Ioc s T), α ≤ q t)
    (hd : ∀ i ∈ I, ∀ᵐ t ∂volume.restrict (Ioc s T),
      HasDerivAt (u i) (f i t - q t*(ξ i)^4*u i t) t)
    (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc s T),
      deriv (bandEnergy I ξ u (n+2)) t + α/4 * bandEnergy I ξ u (n+4) t ≤
        4/α * bandEnergy I ξ f n t := by
  have hh : ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ i ∈ I,
      HasDerivAt (u i) (f i t - q t*(ξ i)^4*u i t) t :=
    (eventually_all_finite I.finite_toSet).mpr hd
  filter_upwards [hq,hh] with t ht hm
  have he : HasDerivAt (bandEnergy I ξ u (n+2))
      (∑ i ∈ I, (1+(ξ i)^2)^(n+2) * (2*u i t*(f i t - q t*(ξ i)^4*u i t))) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    apply (((hm i hi).pow 2).const_mul _).congr_deriv
    push_cast
    ring
  rw [he.deriv,bandEnergy,bandEnergy,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => band_mode hα ht (hξ i hi) n

theorem pass_band (hs : s ≤ T) (hα : 0 < α) (hξ : ∀ i ∈ I, 1 ≤ (ξ i)^2)
    (hq : ∀ᵐ t ∂volume.restrict (Ioc s T), α ≤ q t)
    (hu : ∀ i ∈ I, AbsolutelyContinuousOnInterval (u i) s T)
    (hf : ∀ i ∈ I, IntervalIntegrable (fun t => (f i t)^2) volume s T)
    (hd : ∀ i ∈ I, ∀ᵐ t ∂volume.restrict (Ioc s T),
      HasDerivAt (u i) (f i t - q t*(ξ i)^4*u i t) t)
    (n : ℕ) : ∀ t ∈ Icc s T,
    bandEnergy I ξ u (n+2) t + α/4 * (∫ r in s..t, bandEnergy I ξ u (n+4) r) ≤
      bandEnergy I ξ u (n+2) s + 4/α * (∫ r in s..T, bandEnergy I ξ f n r) := by
  intro t ht
  have hsub : uIcc s t ⊆ uIcc s T := by
    rw [uIcc_of_le hs,uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have ha := (band_ac I ξ u hu (n+2)).mono hsub
  have hh := ((band_ac I ξ u hu (n+4)).mono hsub).continuousOn.intervalIntegrable
    (μ := volume)
  have hi := band_integrable I ξ f hf n
  have he : (∫ r in s..t,
      deriv (bandEnergy I ξ u (n+2)) r + α/4 * bandEnergy I ξ u (n+4) r) ≤
      ∫ r in s..t, 4/α * bandEnergy I ξ f n r := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_mono_ae (ha.intervalIntegrable_deriv.add (hh.const_mul _)).1
      (((hi.mono_set hsub).const_mul _).1)
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
        (band_derivative I ξ u f hα hξ hq hd n))
  rw [intervalIntegral.integral_add ha.intervalIntegrable_deriv (hh.const_mul _),
    ha.integral_deriv_eq_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  have hx := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall (band_nonneg I ξ f n)) hi
  linarith only [he,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4/α)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.band_nonneg
#print axioms LengthGrowth.RotatingFront.Rows.Join.band_mode
#print axioms LengthGrowth.RotatingFront.Rows.Join.band_ac
#print axioms LengthGrowth.RotatingFront.Rows.Join.band_integrable
#print axioms LengthGrowth.RotatingFront.Rows.Join.band_derivative
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_band

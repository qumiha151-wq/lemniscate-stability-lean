import LengthGrowth.ActualFlow.PassBand
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! An integrating factor for a high-frequency block. A lower bound
on the principal coefficient and an almost-everywhere bound on the
forcing energy suffice; the coefficient need not be differentiable. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 650000

theorem mode_time_factor {E : ℝ → ℝ} {s T D F : ℝ} (hs : s ≤ T) (hD : 0 < D)
    (ha : AbsolutelyContinuousOnInterval E s T)
    (hd : ∀ᵐ r ∂volume.restrict (Ioc s T), ∃ x, HasDerivAt E x r ∧ D*(x + D*E r) ≤ F) :
    ∀ t ∈ Icc s T, E t - F/D^2 ≤ Real.exp (-D*(t-s)) * (E s - F/D^2) := by
  intro t ht
  let A (r : ℝ) := Real.exp (D*(r-t)) * (E r - F/D^2)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F/D^2) s T :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have he : ContDiff ℝ 1 (fun r => Real.exp (D*(r-t))) := by fun_prop
  have hA : AbsolutelyContinuousOnInterval A s T :=
    he.contDiffOn.absolutelyContinuousOnInterval.mul (ha.sub hc)
  have hn : ∀ᵐ r ∂volume.restrict (Ioc s T), deriv A r ≤ 0 := by
    filter_upwards [hd] with r hr
    obtain ⟨x,hx,h⟩ := hr
    have hm : D*(E r - F/D^2) + x ≤ 0 := by
      apply (mul_le_mul_iff_right₀ hD).mp
      have hv : D*(D*(F/D^2)) = F := by
        rw [← mul_assoc,← sq,mul_div_cancel₀ _ (pow_ne_zero 2 hD.ne')]
      linarith only [h,hv]
    have he' : HasDerivAt (fun y => Real.exp (D*(y-t))) (Real.exp (D*(r-t))*D) r := by
      apply (((hasDerivAt_id' r).sub_const t).const_mul D).exp.congr_deriv
      ring
    have hdA : HasDerivAt A (Real.exp (D*(r-t)) * (D*(E r - F/D^2) + x)) r := by
      apply (he'.mul (hx.sub_const (F/D^2))).congr_deriv
      ring
    rw [hdA.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hm
  have hsub : uIcc s t ⊆ uIcc s T := by
    rw [uIcc_of_le hs,uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hi : (∫ r in s..t, deriv A r) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonpos_of_ae (ae_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hn)
  rw [(hA.mono hsub).integral_deriv_eq_sub,sub_nonpos] at hi
  simpa only [A,sub_self,mul_zero,Real.exp_zero,one_mul,
    show D*(s-t) = -D*(t-s) by ring] using hi

private theorem mode_dissipation {D a x y g : ℝ} (hD : 0 < D) (ha : D ≤ a*x^4) :
    D * (2*y*(g-a*x^4*y) + D*y^2) ≤ g^2 := by
  linarith only [sq_nonneg (g-D*y),
    mul_nonneg (sub_nonneg.mpr ha) (by positivity : 0 ≤ 2*D*y^2)]

variable {ι : Type*} (I : Finset ι) (ξ : ι → ℝ) (u f : ι → ℝ → ℝ)
    {s T α N F : ℝ} {q : ℝ → ℝ}

theorem mode_block_sharp (hs : s ≤ T) (hα : 0 < α) (hN : 0 < N)
    (hξ : ∀ i ∈ I, N ≤ ξ i)
    (hq : ∀ᵐ t ∂volume.restrict (Ioc s T), α ≤ q t)
    (hu : ∀ i ∈ I, AbsolutelyContinuousOnInterval (u i) s T)
    (hd : ∀ i ∈ I, ∀ᵐ t ∂volume.restrict (Ioc s T),
      HasDerivAt (u i) (f i t - q t*(ξ i)^4*u i t) t)
    (hb : ∀ᵐ t ∂volume.restrict (Ioc s T), bandEnergy I ξ f 0 t ≤ F) :
    ∀ t ∈ Icc s T, bandEnergy I ξ u 0 t - F/(α*N^4)^2 ≤
      Real.exp (-(α*N^4)*(t-s)) * (bandEnergy I ξ u 0 s - F/(α*N^4)^2) := by
  have hD : 0 < α*N^4 := by positivity
  apply mode_time_factor hs hD (band_ac I ξ u hu 0)
  have hh : ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ i ∈ I,
      HasDerivAt (u i) (f i t - q t*(ξ i)^4*u i t) t :=
    (eventually_all_finite I.finite_toSet).mpr hd
  filter_upwards [hq,hh,hb] with t ht hm hf
  have he : HasDerivAt (bandEnergy I ξ u 0)
      (∑ i ∈ I, (1+(ξ i)^2)^0 * (2*u i t*(f i t - q t*(ξ i)^4*u i t))) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    apply (((hm i hi).pow 2).const_mul _).congr_deriv
    push_cast
    ring
  refine ⟨_,he,le_trans ?_ hf⟩
  simp only [bandEnergy,pow_zero,one_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply mode_dissipation hD
  exact mul_le_mul ht (pow_le_pow_left₀ hN.le (hξ i hi) 4) (by positivity) (hα.le.trans ht)

theorem mode_block (hs : s ≤ T) (hα : 0 < α) (hN : 0 < N)
    (hξ : ∀ i ∈ I, N ≤ ξ i)
    (hq : ∀ᵐ t ∂volume.restrict (Ioc s T), α ≤ q t)
    (hu : ∀ i ∈ I, AbsolutelyContinuousOnInterval (u i) s T)
    (hd : ∀ i ∈ I, ∀ᵐ t ∂volume.restrict (Ioc s T),
      HasDerivAt (u i) (f i t - q t*(ξ i)^4*u i t) t)
    (hF : 0 ≤ F)
    (hb : ∀ᵐ t ∂volume.restrict (Ioc s T), bandEnergy I ξ f 0 t ≤ F) :
    ∀ t ∈ Icc s T, bandEnergy I ξ u 0 t ≤
      Real.exp (-(α*N^4)*(t-s))*bandEnergy I ξ u 0 s + F/(α*N^4)^2 := by
  intro t ht
  apply sub_le_iff_le_add.mp
  exact (mode_block_sharp I ξ u f hs hα hN hξ hq hu hd hb t ht).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Real.exp_pos _).le)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_time_factor
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_block_sharp
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_block

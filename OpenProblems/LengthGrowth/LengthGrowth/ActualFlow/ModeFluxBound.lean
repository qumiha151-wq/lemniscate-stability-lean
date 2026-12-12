import LengthGrowth.ActualFlow.ModeFlux
import LengthGrowth.ActualFlow.ModeInitial
import LengthGrowth.ActualFlow.ModeOde
import LengthGrowth.ActualFlow.PassBand

/-! The spatial flux identity gains one power of frequency compared
with estimating the second derivative term directly. The exceptional
set of times is independent of both the band and the cutoff. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 650000

theorem mode_square_cont {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => (endNorm 1 (f t))^2) := by
  have h₂ : Continuous (Function.uncurry (fun t z => (f t z)^2)) := by
    change Continuous (fun p : ℝ × ℝ => (Function.uncurry f p)^2)
    fun_prop
  have hc := modePair_cont h₂
    (continuous_const (y := (1:ℝ)))
  apply hc.congr
  intro t
  simp only [modePair,mul_one,endNorm,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem mode_flux_scalar {l N ξ : ℝ} (hl : 1 ≤ l) (hn : 1 ≤ N)
    (hx : 1 ≤ ξ) (hu : ξ ≤ 2*N) (a b : ℝ) :
    ((5/2)*l⁻¹^2*ξ*a + b)^2 ≤ (50*a^2 + 2*b^2)*N^2 := by
  let d := (5/2)*l⁻¹^2*ξ
  have h₁ := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hl))
    (inv_le_one_of_one_le₀ hl) (n := 2)
  have h₂ : d ≤ 5*N := by
    have h := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hx)
    unfold d
    linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hy := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd h₂ 2) (sq_nonneg a)
  have hz := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hn 2) (sq_nonneg b)
  change (d*a+b)^2 ≤ _
  linarith only [sq_nonneg (d*a-b),hy,hz]

private theorem mode_flux_band {l N : ℝ} {J : Fin 5 → ℝ → ℝ}
    (hl : 1 ≤ l) (hn : 1 ≤ N) (I : Finset ℕ)
    (hu : ∀ i ∈ I, mode_freq i ≤ 2*N)
    (hf : Continuous (modeFlux J)) (hr : Continuous (modeRest l J))
    (he : ∀ ξ : ℝ, Real.cos ξ = 0 →
      modePair (fixedLower l J) (modeSin ξ) =
        (5/2)*l⁻¹^2*ξ * modePair (modeFlux J) (fun z => Real.cos (ξ*z)) +
          modePair (modeRest l J) (modeSin ξ)) :
    (∑ i ∈ I, (modePair (fixedLower l J) (modeSin (mode_freq i)))^2) ≤
      (25*(endNorm 1 (modeFlux J))^2 + (endNorm 1 (modeRest l J))^2)*N^2 := by
  let A := fun i => modePair (modeFlux J) (fun z => Real.cos (mode_freq i*z))
  let B := fun i => modePair (modeRest l J) (modeSin (mode_freq i))
  have hx (i : ℕ) (_ : i ∈ I) : 0 < mode_freq i := zero_lt_one.trans_le (mode_freq_ge i)
  have hc (i : ℕ) (_ : i ∈ I) : Real.cos (mode_freq i) = 0 := mode_freq_cos i
  have hA : ∑ i ∈ I, (A i)^2 ≤ (endNorm 1 (modeFlux J))^2 / 2 :=
    mode_bessel_cos I mode_freq hx hc mode_freq_injective.injOn (read_mem hf 1)
  have hB : ∑ i ∈ I, (B i)^2 ≤ (endNorm 1 (modeRest l J))^2 / 2 :=
    mode_bessel_sin I mode_freq hx hc mode_freq_injective.injOn (read_mem hr 1)
  refine le_trans (b := ∑ i ∈ I, (50*(A i)^2 + 2*(B i)^2)*N^2) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    rw [he _ (mode_freq_cos i)]
    exact mode_flux_scalar hl hn (mode_freq_ge i) (hu i hi) (A i) (B i)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (by linarith only [hA,hB]) (sq_nonneg _)

theorem UnitFlow.mode_flux_bound {R ω : ℝ} {l : ℝ → ℝ}
    {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} (h : UnitFlow R ω l W Q)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), ∀ N : ℝ, 1 ≤ N →
      ∀ I : Finset ℕ, (∀ i ∈ I, mode_freq i ≤ 2*N) →
      bandEnergy I mode_freq (fun i => modeForce l W (mode_freq i)) 0 t ≤ C*N^2 := by
  let F (t : ℝ) := 25*(endNorm 1 (modeFlux (W t)))^2 + (endNorm 1 (modeRest (l t) (W t)))^2
  have hf : Continuous F := (continuous_const.mul (mode_square_cont h.modeFlux_cont)).add
    (mode_square_cont h.modeRest_cont)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).bddAbove_image hf.continuousOn
  have h₀ : F 0 ≤ C := hC (mem_image_of_mem F (left_mem_Icc.mpr hT.le))
  refine ⟨C,le_trans (by unfold F; positivity) h₀,?_⟩
  have hμ : volume.restrict (Ioc (0:ℝ) T) ≤ half :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hμ h.mode_flux] with t ht he
  intro N hn I hu
  have hb : F t ≤ C := hC (mem_image_of_mem F (Ioc_subset_Icc_self ht))
  simp only [bandEnergy,pow_zero,one_mul,modeForce]
  exact (mode_flux_band (h.lower t) hn I hu (h.modeFlux_cont.uncurry_left t)
    (h.modeRest_cont.uncurry_left t) he).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_square_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_flux_bound


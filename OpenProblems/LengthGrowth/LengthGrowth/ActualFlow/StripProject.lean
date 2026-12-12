import LengthGrowth.ActualFlow.StripBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Uniform projection estimates on a compact strip. Each spatial derivative
switches the mixed sine and cosine tests. The endpoint data eliminate both
boundary terms at every step. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 700000

variable {a T : ℝ} {n : ℕ} {b : Bool} {f g : ℝ → ℝ → ℝ}

private theorem strip_parts {u v φ ψ : ℝ → ℝ} {c : ℝ}
    (hv : ContinuousOn v (Icc (0:ℝ) 1))
    (hd : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (v z) (Icc 0 1) z)
    (hψ : Continuous ψ) (hφ : ∀ z, HasDerivAt φ (c*ψ z) z)
    (h₀ : φ 0 * u 0 = 0) (h₁ : φ 1 * u 1 = 0) :
    modePair v φ = -c * modePair u ψ := by
  have hj : ∀ z ∈ uIcc (0:ℝ) 1, HasDerivWithinAt u (v z) (uIcc 0 1) z := by
    rw [uIcc_of_le zero_le_one]
    exact hd
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := φ) (u' := fun z => c*ψ z)
    (fun z _ => (hφ z).hasDerivWithinAt) hj
    ((continuous_const.mul hψ).intervalIntegrable 0 1)
    (hv.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    h₁,h₀,sub_zero,zero_sub] at hi
  unfold modePair
  calc
    _ = ∫ z in Ioc (0:ℝ) 1, φ z * v z :=
      integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    _ = _ := by
      rw [hi,neg_mul,← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring

private def stripWave (b : Bool) (i : ℕ) : ℝ → ℝ :=
  if b then modeSin (mode_freq i) else fun z => Real.cos (mode_freq i*z)

private theorem strip_step (hf : StripZero a T b (!b) f)
    (hg : StripZero a T (!b) b g) (hd : StripLink a T f g)
    {t : ℝ} (ht : t ∈ Icc a T) (i : ℕ) :
    (mode_freq i * modePair (f t) (stripWave b i))^2 =
      (modePair (g t) (stripWave (!b) i))^2 := by
  cases b with
  | false =>
    have hs (z : ℝ) : HasDerivAt (modeSin (mode_freq i))
        (mode_freq i * Real.cos (mode_freq i*z)) z := by
      apply ((hasDerivAt_id' z).const_mul (mode_freq i)).sin.congr_deriv
      ring
    have he := strip_parts (hg.slice ht) (hd t ht)
      (ψ := fun z => Real.cos (mode_freq i*z)) (by fun_prop) hs
      (by simp [modeSin]) (by simp [hf.right rfl t ht])
    change (mode_freq i * modePair (f t) (fun z => Real.cos (mode_freq i*z)))^2 =
      (modePair (g t) (modeSin (mode_freq i)))^2
    rw [he,neg_mul,neg_sq]
  | true =>
    have hc (z : ℝ) : HasDerivAt (fun r => Real.cos (mode_freq i*r))
        (-mode_freq i * modeSin (mode_freq i) z) z := by
      apply ((hasDerivAt_id' z).const_mul (mode_freq i)).cos.congr_deriv
      unfold modeSin
      ring
    have he := strip_parts (hg.slice ht) (hd t ht) (modeSin_cont (mode_freq i)) hc
      (by simp [hf.left rfl t ht]) (by simp [mode_freq_cos])
    change (mode_freq i * modePair (f t) (modeSin (mode_freq i)))^2 =
      (modePair (g t) (fun z => Real.cos (mode_freq i*z)))^2
    rw [he,neg_neg]

private theorem strip_weight (h : Strip a T n b (!b) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ I : Finset ℕ,
      ∑ i ∈ I, (mode_freq i)^(2*n) * (modePair (f t) (stripWave b i))^2 ≤ C := by
  induction n generalizing b f with
  | zero =>
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h.base.cont
    refine ⟨C^2/2,by positivity,?_⟩
    intro t ht I
    have hv := h.base.slice ht
    have hi : Integrable (fun z => (f t z)^2) (endMeasure 1) :=
      ((hv.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hm : MemLp (f t) 2 (endMeasure 1) :=
      (memLp_two_iff_integrable_sq
        ((hv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr hi
    have he : (endNorm 1 (f t))^2 ≤ C^2 := by
      rw [endNorm,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      calc
        _ ≤ ∫ _z in Ioc (0:ℝ) 1, C^2 := by
          apply integral_mono_ae hi (integrable_const _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
          have hh : |f t z| ≤ C := by
            simpa only [Real.norm_eq_abs,Function.uncurry_apply_pair] using
              hC (t,z) ⟨ht,Ioc_subset_Icc_self hz⟩
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hh 2
        _ = _ := by
          rw [← intervalIntegral.integral_of_le zero_le_one]
          simp
    have hx : ∀ i ∈ I, 0 < mode_freq i := fun i _ => zero_lt_one.trans_le (mode_freq_ge i)
    have hc : ∀ i ∈ I, Real.cos (mode_freq i) = 0 := fun i _ => mode_freq_cos i
    simp only [Nat.mul_zero,pow_zero,one_mul]
    refine le_trans ?_ (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2))
    cases b
    · exact mode_bessel_cos I mode_freq hx hc mode_freq_injective.injOn hm
    · exact mode_bessel_sin I mode_freq hx hc mode_freq_injective.injOn hm
  | succ n ih =>
    obtain ⟨g,hd,hg⟩ := h.step
    obtain ⟨C,hC,hg'⟩ := ih hg
    refine ⟨C,hC,?_⟩
    intro t ht I
    refine le_trans (le_of_eq ?_) (hg' t ht I)
    apply Finset.sum_congr rfl
    intro i _
    have hz := strip_step h.base (by simpa only [Bool.not_not] using hg.base) hd ht i
    rw [Nat.mul_succ,pow_add,mul_assoc,← mul_pow,hz]

private theorem strip_project (h : Strip a T n b (!b) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ N : ℝ, 1 ≤ N → ∀ I : Finset ℕ,
      (∀ i ∈ I, N ≤ mode_freq i) →
      N^(2*n) * (∑ i ∈ I, (modePair (f t) (stripWave b i))^2) ≤ C := by
  obtain ⟨C,hC,hb⟩ := strip_weight h
  refine ⟨C,hC,?_⟩
  intro t ht N hN I hI
  refine le_trans ?_ (hb t ht I)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hN) (hI i hi) _) (sq_nonneg _)

theorem Strip.sin_bound (h : Strip a T n true false f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ N : ℝ, 1 ≤ N → ∀ I : Finset ℕ,
      (∀ i ∈ I, N ≤ mode_freq i) →
      N^(2*n) * (∑ i ∈ I, (modePair (f t) (modeSin (mode_freq i)))^2) ≤ C :=
  strip_project (b := true) h

theorem Strip.cos_bound (h : Strip a T n false true f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ N : ℝ, 1 ≤ N → ∀ I : Finset ℕ,
      (∀ i ∈ I, N ≤ mode_freq i) →
      N^(2*n) * (∑ i ∈ I, (modePair (f t) (fun z => Real.cos (mode_freq i*z)))^2) ≤ C :=
  strip_project (b := false) h

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.sin_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.cos_bound

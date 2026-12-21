import LengthGrowth.TwoEnds.NeumannBessel

/-! # Derivative weighted projection bounds with matching parity at both ends -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann

namespace Bands
variable {a T : ℝ} {n : ℕ} {b : Bool} {f g : ℝ → ℝ → ℝ}

private theorem parts {u v φ ψ : ℝ → ℝ} {c : ℝ}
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

private def basis (b : Bool) (i : ℕ) : ℝ → ℝ :=
  if b then modeSin (nu i) else fun z => Real.cos (nu i*z)

private theorem project_step (hf : StripZero a T b b f)
    (hg : StripZero a T (!b) (!b) g) (hd : StripLink a T f g)
    {t : ℝ} (ht : t ∈ Icc a T) (i : ℕ) :
    (nu i * modePair (f t) (basis b i))^2 =
      (modePair (g t) (basis (!b) i))^2 := by
  cases b with
  | false =>
    have hs (z : ℝ) : HasDerivAt (modeSin (nu i))
        (nu i * Real.cos (nu i*z)) z := by
      apply ((hasDerivAt_id' z).const_mul (nu i)).sin.congr_deriv
      ring
    have he := parts (hg.slice ht) (hd t ht)
      (ψ := fun z => Real.cos (nu i*z)) (by fun_prop) hs
      (by simp [modeSin]) (by simp [modeSin,nu_sin])
    change (nu i * modePair (f t) (fun z => Real.cos (nu i*z)))^2 =
      (modePair (g t) (modeSin (nu i)))^2
    rw [he,neg_mul,neg_sq]
  | true =>
    have hc (z : ℝ) : HasDerivAt (fun r => Real.cos (nu i*r))
        (-nu i * modeSin (nu i) z) z := by
      apply ((hasDerivAt_id' z).const_mul (nu i)).cos.congr_deriv
      unfold modeSin
      ring
    have he := parts (hg.slice ht) (hd t ht) (modeSin_cont (nu i)) hc
      (by simp [hf.left rfl t ht]) (by simp [hf.right rfl t ht])
    change (nu i * modePair (f t) (modeSin (nu i)))^2 =
      (modePair (g t) (fun z => Real.cos (nu i*z)))^2
    rw [he,neg_neg]

private theorem weight_bound (h : Strip a T n b b f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ I : Finset ℕ,
      ∑ i ∈ I, (nu i)^(2*n) * (modePair (f t) (basis b i))^2 ≤ C := by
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
    have hx : ∀ i ∈ I, 0 < nu i := fun i _ => zero_lt_one.trans_le (nu_ge i)
    have hc : ∀ i ∈ I, Real.sin (nu i) = 0 := fun i _ => nu_sin i
    simp only [Nat.mul_zero,pow_zero,one_mul]
    refine le_trans ?_ (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2))
    cases b
    · exact bessel_cos I nu hx hc nu_injective.injOn hm
    · exact bessel_sin I nu hx hc nu_injective.injOn hm
  | succ n ih =>
    obtain ⟨g,hd,hg⟩ := h.step
    obtain ⟨C,hC,hg'⟩ := ih hg
    refine ⟨C,hC,?_⟩
    intro t ht I
    refine le_trans (le_of_eq ?_) (hg' t ht I)
    apply Finset.sum_congr rfl
    intro i _
    have hz := project_step h.base hg.base hd ht i
    rw [Nat.mul_succ,pow_add,mul_assoc,← mul_pow,hz]

private theorem project (h : Strip a T n b b f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ N : ℝ, 1 ≤ N → ∀ I : Finset ℕ,
      (∀ i ∈ I, N ≤ nu i) →
      N^(2*n) * (∑ i ∈ I, (modePair (f t) (basis b i))^2) ≤ C := by
  obtain ⟨C,hC,hb⟩ := weight_bound h
  refine ⟨C,hC,?_⟩
  intro t ht N hN I hI
  refine le_trans ?_ (hb t ht I)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hN) (hI i hi) _) (sq_nonneg _)

theorem sin_bound (h : Strip a T n true true f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ N : ℝ, 1 ≤ N → ∀ I : Finset ℕ,
      (∀ i ∈ I, N ≤ nu i) →
      N^(2*n) * (∑ i ∈ I, (modePair (f t) (modeSin (nu i)))^2) ≤ C :=
  project (b := true) h

theorem cos_bound (h : Strip a T n false false f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ N : ℝ, 1 ≤ N → ∀ I : Finset ℕ,
      (∀ i ∈ I, N ≤ nu i) →
      N^(2*n) * (∑ i ∈ I, (modePair (f t) (fun z => Real.cos (nu i*z)))^2) ≤ C :=
  project (b := false) h


end Bands
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Bands.sin_bound
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Bands.cos_bound

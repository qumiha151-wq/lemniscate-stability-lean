import LengthGrowth.ActualFlow.RadialProjectedPDE
import LengthGrowth.ActualFlow.RadialWindowRegularity
import Mathlib.Analysis.PSeries

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace LengthGrowth.RadialWiener.Coefficients

theorem coefficient_sup_bound {f : ℝ → ℂ} {M : ℝ}
    (bound : ∀ x ∈ Icc 0 period, ‖f x‖ ≤ M) (n : ℤ) : ‖coeff f n‖ ≤ M := by
  rw [coeff_integral,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr period_pos)]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=period) (f:=fun s=>character n s*f s) (C:=M) (by
      intro s hs
      rw [norm_mul,show ‖character n s‖=1 by rw [character,fourier_apply,Circle.norm_coe],one_mul]
      exact bound s (by simpa only [uIcc_of_le period_pos.le] using (uIoc_subset_uIcc hs)))
  rw [sub_zero,abs_of_pos period_pos] at b
  exact (mul_le_mul_of_nonneg_left b (one_div_pos.mpr period_pos).le).trans_eq (by field_simp [period_pos.ne'])

private theorem nonzero_weight (m : ℝ) (hm : 0 < m) {n : ℤ} (hn : n ≠ 0) :
    weight (coverFreq m n) ≤ (1+1/m)*|(n:ℝ)| := by
  unfold weight coverFreq
  rw [abs_div,abs_of_pos hm]
  have lower : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [div_eq_mul_inv,one_div]
  nlinarith

theorem smooth_spectral_regularity {m : ℝ} (hm : 0 < m) (j : ℕ) (H : ℝ → ℝ → ℂ)
    (joint : Continuous (fun z : ℝ×ℝ => H z.1 z.2))
    (spatial : ∀ t, ContDiff ℝ ∞ (H t)) (per : ∀ t, Function.Periodic (H t) period)
    (higher : Continuous (fun z : ℝ×ℝ => iteratedDeriv (j+2) (H z.1) z.2)) :
    RegularSeries (fun n => weight (coverFreq m n)^j) (fun n t => coeff (H t) n) := by
  have wp (n : ℤ) : 0 ≤ weight (coverFreq m n) := by unfold weight; positivity
  apply regular_of_local_envelopes _ (fun n => pow_nonneg (wp n) _)
  · intro n
    simp only [coeff_integral]
    have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun t s=>character n s*H t s) (((character_cont n).comp continuous_snd).mul joint) 0 period
    exact c.const_smul (1/period : ℝ)
  · intro a b _
    let D := fun (z : ℝ×ℝ) => ‖H z.1 z.2‖+‖iteratedDeriv (j+2) (H z.1) z.2‖
    obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=a) (b:=b)).prod (isCompact_Icc (a:=0) (b:=period))).bddAbove_image
      (joint.norm.add higher.norm).continuousOn
    let M := max B 0
    have mp : 0 ≤ M := le_max_right ..
    have bound (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ Icc 0 period) : D (t,x) ≤ M :=
      (hB (mem_image_of_mem _ (show (t,x) ∈ Icc a b ×ˢ Icc 0 period from ⟨ht,hx⟩))).trans (le_max_left ..)
    let A := (1+1/m)^j * M
    let z := fun n : ℤ => if n=0 then M else 0
    have sz : Summable z := by
      apply summable_of_hasFiniteSupport
      apply Set.Finite.subset (Set.finite_singleton (0:ℤ))
      intro n hn
      by_contra ne
      exact hn (by simp [z,show n≠0 from ne])
    have sq := (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
    refine ⟨_,sz.add (sq.mul_left A),?_⟩
    intro n t ht
    by_cases hn : n=0
    · subst n
      have c := coefficient_sup_bound (f:=H t) (M:=M) (fun x hx =>
        (le_add_of_nonneg_right (norm_nonneg _)).trans (bound t ht x hx)) 0
      simpa [z,coverFreq,weight] using c
    · have c := coefficient_sup_bound (f:=iteratedDeriv (j+2) (H t)) (M:=M) (fun x hx =>
        (le_add_of_nonneg_left (norm_nonneg _)).trans (bound t ht x hx)) n
      rw [coeff_derivative_order (per t) (spatial t),norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_intCast] at c
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wp n) (nonzero_weight m hm hn) j)
        (norm_nonneg (coeff (H t) n))
      rw [mul_pow] at h
      have npos : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
      simp only [z,if_neg hn,zero_add,mul_one_div]
      apply (le_div_iff₀ npos).mpr
      calc
        _ ≤ ((1+1/m)^j * |(n:ℝ)|^j * ‖coeff (H t) n‖) * (n:ℝ)^2 :=
          mul_le_mul_of_nonneg_right h npos.le
        _ = (1+1/m)^j * (|(n:ℝ)|^(j+2)*‖coeff (H t) n‖) := by rw [pow_add,sq_abs];ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c (by positivity)

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.smooth_spectral_regularity

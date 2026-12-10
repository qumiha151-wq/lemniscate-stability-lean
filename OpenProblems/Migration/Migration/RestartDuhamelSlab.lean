import Migration.RestartDuhamelProjection
import Mathlib.Analysis.PSeries

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.PhysicalModes

/-- A periodic angular field on the closed launch interval, with four jointly
continuous spatial derivatives at the orders used by the estimates. -/
structure SmoothSlab (h : ℝ) where
  angle : Icc (0:ℝ) h → ℝ → ℂ
  continuous : Continuous (fun z:Icc (0:ℝ) h × ℝ=>angle z.1 z.2)
  periodic : ∀t,Function.Periodic (angle t) period
  smooth : ∀t,ContDiff ℝ 4 (angle t)
  continuousFourth : Continuous (fun z:Icc (0:ℝ) h × ℝ=>iteratedDeriv 4 (angle z.1) z.2)

variable {h : ℝ}

theorem coeff_bound {f:ℝ→ℂ} {M:ℝ} (bound:∀s∈Icc 0 period,‖f s‖≤M) (n:ℤ) :
    ‖coeff f n‖≤M := by
  rw [coeff_integral,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr period_pos)]
  have b:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=period) (f:=fun s=>character n s*f s) (C:=M) (by
      intro s hs
      rw [norm_mul,show ‖character n s‖=1 by rw [character,fourier_apply,Circle.norm_coe],one_mul]
      exact bound s (by simpa only [uIcc_of_le period_pos.le] using (uIoc_subset_uIcc hs)))
  rw [sub_zero,abs_of_pos period_pos] at b
  exact (mul_le_mul_of_nonneg_left b (one_div_pos.mpr period_pos).le).trans_eq
    (by field_simp [period_pos.ne'])

def SmoothSlab.weighted (c : SmoothSlab h) (n:ℤ) : Path h :=
  ⟨fun t=>(1+(n:ℝ)^2:ℝ) • coeff (c.angle t) n,by
    simp only [coeff_integral]
    have hi:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=volume) (f:=fun t s=>character n s*c.angle t s)
      (((character_cont n).comp continuous_snd).mul c.continuous) 0 period
    exact (hi.const_smul (1/period:ℝ)).const_smul (1+(n:ℝ)^2:ℝ)⟩

theorem SmoothSlab.fourth_cap (c : SmoothSlab h) :
    ∃M:ℝ,0≤M ∧ ∀(t:Icc (0:ℝ) h)(s:ℝ),s∈Icc 0 period→‖iteratedDeriv 4 (c.angle t) s‖≤M := by
  obtain ⟨B,hB⟩:=((isCompact_univ (X:=Icc (0:ℝ) h)).prod (isCompact_Icc (a:=0) (b:=period))).bddAbove_image
    c.continuousFourth.norm.continuousOn
  refine ⟨max 0 B,le_max_left ..,?_⟩
  intro t s hs
  exact (hB (mem_image_of_mem _ (show (t,s)∈univ ×ˢ Icc 0 period from ⟨mem_univ _,hs⟩))).trans (le_max_right ..)

private theorem norm_weighted_le (c : SmoothSlab h) (n : ℤ) (hn:n≠0) {M:ℝ} (hm:0≤M)
    (cap:∀(t:Icc (0:ℝ) h)(s:ℝ),s∈Icc 0 period→‖iteratedDeriv 4 (c.angle t) s‖≤M) :
    ‖c.weighted n‖≤2*M*(1/(n:ℝ)^2) := by
  have h1 : 1≤(n:ℝ)^2 := by
    have hi : (1:ℤ)≤n^2 := by nlinarith [Int.one_le_abs hn,sq_abs n,sq_nonneg (|n|-1)]
    exact_mod_cast hi
  have pos : 0<(n:ℝ)^2 := lt_of_lt_of_le zero_lt_one h1
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  have b:=coeff_bound (cap t) n
  rw [coeff_iterated_four (c.periodic t) (c.smooth t),norm_mul,norm_pow,Complex.norm_intCast,
    ←abs_pow,abs_of_nonneg (by positivity : 0≤(n:ℝ)^4)] at b
  change ‖(1+(n:ℝ)^2:ℝ) • coeff (c.angle t) n‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_one_div]
  apply (le_div_iff₀ pos).2
  nlinarith only [b,mul_nonneg (show 0≤(n:ℝ)^2*((n:ℝ)^2-1) from mul_nonneg pos.le (sub_nonneg.mpr h1))
    (norm_nonneg (coeff (c.angle t) n))]

def SmoothSlab.spectrum (c : SmoothSlab h) : Spectrum h := by
  refine ⟨c.weighted,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  obtain ⟨M,hm,cap⟩:=c.fourth_cap
  let z:=fun n:ℤ=>if n=0 then ‖c.weighted 0‖ else 0
  have sz : Summable z := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton (0:ℤ))
    intro n hn
    by_contra ne
    exact hn (by simp [z,show n≠0 from ne])
  have sq:= (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (sz.add (sq.mul_left (2*M)))
  intro n
  by_cases hn:n=0
  · subst n;simp [z]
  · simpa [z,hn] using norm_weighted_le c n hn hm cap

@[simp] theorem SmoothSlab.spectrum_apply (c : SmoothSlab h) (n:ℤ) (t:Icc (0:ℝ) h) :
    c.spectrum n t=(1+(n:ℝ)^2:ℝ) • coeff (c.angle t) n := rfl

end MigrationGeometry.RestartDuhamel.PhysicalModes
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab.spectrum

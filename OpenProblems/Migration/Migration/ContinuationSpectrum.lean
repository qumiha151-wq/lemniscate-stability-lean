import Migration.ContinuationSpectrumMode
import Migration.ContinuationSpectrumCoeff

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1000000

private theorem mode_from_max {h u C : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (n : ℤ) (hmax : max 1 (h*(n:ℝ)^4)*u ≤ h*((1+(n:ℝ)^2)*C)) :
    u ≤ (if n=0 then h*C else 0) + 2*C*(1/(n:ℝ)^2) := by
  by_cases hn : n=0
  · subst n
    simpa using hmax
  rw [if_neg hn,zero_add]
  rcases hh.eq_or_lt with h0|h0
  · subst h
    have hn0 : u ≤ 0 := by simpa using hmax
    exact hn0.trans (by positivity)
  have sq : 1 ≤ (n:ℝ)^2 := by
    have hi : (1:ℤ) ≤ n^2 := by nlinarith [Int.one_le_abs hn,sq_abs n,sq_nonneg (|n|-1)]
    exact_mod_cast hi
  have np := zero_lt_one.trans_le sq
  have le := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (h*(n:ℝ)^4)) hu).trans hmax
  rw [mul_assoc] at le
  have all := (mul_le_mul_iff_right₀ h0).mp le
  rw [mul_one_div,le_div_iff₀ np]
  apply (mul_le_mul_iff_left₀ np).mp
  nlinarith only [all,mul_nonneg (sub_nonneg.mpr sq) hc]

private theorem heat_contract {t : ℝ} (ht : 0 ≤ t) (n : ℤ) (z : ℂ) :
    ‖(Real.exp (-t*(n:ℝ)^4):ℂ)*z‖ ≤ ‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)))

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.data_mode_bound (p : PhasePath h θ) {K : ℝ} (hk : 1 ≤ K)
    (he : ∀ t ∈ Icc 0 h, jetEn 1 (θ t) ≤ K ∧ jetEn 2 (θ t) ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 h) (n : ℤ) :
    ‖realData (θ t) (p.periodic t) (p.smooth t) n‖ ≤
      ‖realData (θ 0) (p.periodic 0) (p.smooth 0) n‖ +
      ((if n=0 then h*forcingCost K else 0) + 2*forcingCost K*(1/(n:ℝ)^2)) := by
  let F := fun s => (1+(n:ℝ)^2) • coeff (fun x => (phaseNonlin (θ s) x:ℂ)) n
  have c : Continuous F := continuous_weighted_coeff (u:=fun s => phaseNonlin (θ s))
    p.nonlin_cont n
  have b (s : ℝ) (hs : s ∈ Icc 0 t) : ‖F s‖ ≤ (1+(n:ℝ)^2)*forcingCost K := by
    have e := he s ⟨hs.1,hs.2.trans ht.2⟩
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (forcing_coeff (p.smooth s) (p.periodic s) hk e.1 e.2 n)
      (by positivity)
  have gain : ‖mode n F t‖ ≤ (if n=0 then h*forcingCost K else 0) + 2*forcingCost K*(1/(n:ℝ)^2) :=
    mode_from_max (ht.1.trans ht.2) (norm_nonneg _) (forcingCost_nonneg hk) n
      (CartesianSlab.duhamel_mode ht.1 ht.2 c b)
  rw [p.data_duhamel n ht]
  exact (norm_add_le _ _).trans (add_le_add (heat_contract ht.1 n _) gain)

private theorem data_sum (x : Data) : ∑' n, ‖x n‖ = ‖x‖ := by
  simpa using (lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal) x).symm

private theorem data_summable (x : Data) : Summable (fun n => ‖x n‖) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (1:ENNReal).toReal)

/-- Uniform restart cost on a bounded native time interval. The nonconstant
modes enjoy the full fourth-order gain, with a separate linear zero-mode cost. -/
theorem PhasePath.spectral_bound (p : PhasePath h θ) {K : ℝ} (hk : 1 ≤ K)
    (he : ∀ t ∈ Icc 0 h, jetEn 1 (θ t) ≤ K ∧ jetEn 2 (θ t) ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖realData (θ t) (p.periodic t) (p.smooth t)‖ ≤
      ‖realData (θ 0) (p.periodic 0) (p.smooth 0)‖ + spectrumCost K h := by
  let d := realData (θ t) (p.periodic t) (p.smooth t)
  let d₀ := realData (θ 0) (p.periodic 0) (p.smooth 0)
  let z := fun n : ℤ => if n=0 then h*forcingCost K else 0
  have sz : Summable z := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton (0:ℤ))
    intro n hn
    by_contra ne
    exact hn (by simp [z, show n≠0 from ne])
  have sq := (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
  have sb := sq.mul_left (2*forcingCost K)
  have le := (data_summable d).tsum_le_tsum (p.data_mode_bound hk he ht)
    ((data_summable d₀).add (sz.add sb))
  rw [data_sum, (data_summable d₀).tsum_add (sz.add sb), data_sum,
    sz.tsum_add sb,tsum_mul_left] at le
  have zz : ∑' n, z n = h*forcingCost K := by simp [z]
  rw [zz] at le
  exact le

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.spectral_bound

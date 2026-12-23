import Migration.Carrier.Ordinary.AngularThreshold

/-! # Restart cost for the periodic part of a turning angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


theorem forcing_coeff {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) {K : ℝ} (hk : 1 ≤ K)
    (hu : allowance m f ≤ K) (hv : jetEn 2 f ≤ K) (n : ℤ) :
    ‖coeff (fun s => (phaseNonlin (angle m f) s:ℂ)) n‖ ≤ forcingCost K := by
  let N := phaseNonlin (angle m f)
  have c : Continuous N := phaseNonlin_cont (smooth_angle m sm)
  have d : Continuous (fun s => character n s * (N s:ℂ)) :=
    (character_cont n).mul (Complex.continuous_ofReal.comp c)
  have i : Continuous (fun s => 1 + N s ^ 2) := by fun_prop
  have step (s : ℝ) (_ : s ∈ Icc 0 period) :
      ‖character n s * (N s:ℂ)‖ ≤ 1 + N s ^ 2 := by
    rw [norm_mul,show ‖character n s‖=1 by rw [character,fourier_apply,Circle.norm_coe],
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (N s+1)], by nlinarith [sq_nonneg (N s-1)]⟩
  have q := (intervalIntegral.norm_integral_le_integral_norm
    (f:=fun s => character n s * (N s:ℂ)) PhysicalModes.period_pos.le).trans
      (intervalIntegral.integral_mono_on (μ:=volume) PhysicalModes.period_pos.le
        (d.norm.intervalIntegrable ..) (i.intervalIntegrable ..) step)
  rw [intervalIntegral.integral_add (f:=fun _ => (1:ℝ)) (g:=fun s => N s ^ 2)
      intervalIntegrable_const ((c.pow 2).intervalIntegrable ..),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at q
  rw [coeff_integral,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr PhysicalModes.period_pos),forcingCost]
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr PhysicalModes.period_pos).le
  apply q.trans
  have h2 := jetEn_nonneg 2 f
  have h0 := zero_le_one.trans hk
  exact add_le_add_right ((wound_forcing sm per hk hu).trans (by gcongr)) _

end

/-! ## Projection of the periodic remainder -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


/-- The phase mode equation, with the weight used in the restart space. -/
theorem Pathway.data_deriv (p : Pathway h m θ) (n : ℤ)
    {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun s => realData (θ s) (p.periodic s) (p.smooth s) n)
      ((1+(n:ℝ)^2) • coeff (fun x => (phaseNonlin (angle m (θ t)) x:ℂ)) n -
        (n:ℝ)^4 • realData (θ t) (p.periodic t) (p.smooth t) n) t := by
  let F := fun t x => (θ t x:ℂ)
  let N := fun t x => (phaseNonlin (angle m (θ t)) x:ℂ)
  have sm (s : ℝ) : ContDiff ℝ 4 (F s) :=
    (Complex.ofRealCLM.contDiff.comp (p.smooth s)).of_le (by decide)
  have four (s : ℝ) : iteratedDeriv 4 (F s) =
      fun x => ((iteratedDeriv 4 (θ s) x:ℝ):ℂ) :=
    cast_angular_jet ((p.smooth s).of_le (by decide)) le_rfl
  have c4 : Continuous (fun z : ℝ × ℝ => iteratedDeriv 4 (F z.1) z.2) := by
    simp_rw [four]
    exact Complex.continuous_ofReal.comp (p.joint 4)
  have eq (s : ℝ) (hs : s ∈ Ioo 0 h) (x : ℝ) (_ : x ∈ Icc 0 period) :
      HasDerivAt (fun r => F r x) (N s x - iteratedDeriv 4 (F s) x) s := by
    apply (p.rate s hs x).ofReal_comp.congr_deriv
    rw [phaseRate_split,angle_d4 m ((p.smooth s).differentiable (by simp)), four, Complex.ofReal_add, Complex.ofReal_neg]
    dsimp [N]
    ring
  exact project_pde (F:=F) (N:=N) isOpen_Ioo
    (Complex.continuous_ofReal.comp p.cont).continuousOn
    (Complex.continuous_ofReal.comp p.nonlin_cont).continuousOn c4.continuousOn
    (fun s _ x => congrArg Complex.ofReal (p.periodic s x))
    (fun s _ => sm s)
    (fun s _ => Complex.continuous_ofReal.comp (phaseNonlin_cont (p.angular s)))
    eq n ht

theorem Pathway.data_duhamel (p : Pathway h m θ) (n : ℤ) {t : ℝ} (ht : t ∈ Icc 0 h) :
    realData (θ t) (p.periodic t) (p.smooth t) n =
    (Real.exp (-t*(n:ℝ)^4):ℂ)*realData (θ 0) (p.periodic 0) (p.smooth 0) n +
    RestartDuhamel.mode n (fun s => (1+(n:ℝ)^2) • coeff (fun x => (phaseNonlin (angle m (θ s)) x:ℂ)) n) t :=
  mode_of_deriv (n:=(n:ℝ)) ht.1 (continuous_weighted_coeff p.cont n)
    (continuous_weighted_coeff (u:=fun s => phaseNonlin (angle m (θ s))) p.nonlin_cont n)
    (fun _ hs => p.data_deriv n ⟨hs.1,hs.2.trans_le ht.2⟩)

end

/-! ## A restart norm bound for the periodic remainder -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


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

theorem Pathway.data_mode_bound (p : Pathway h m θ) {K : ℝ} (hk : 1 ≤ K)
    (he : ∀ t ∈ Icc 0 h, allowance m (θ t) ≤ K ∧ jetEn 2 (θ t) ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 h) (n : ℤ) :
    ‖realData (θ t) (p.periodic t) (p.smooth t) n‖ ≤
      ‖realData (θ 0) (p.periodic 0) (p.smooth 0) n‖ +
      ((if n=0 then h*forcingCost K else 0) + 2*forcingCost K*(1/(n:ℝ)^2)) := by
  let F := fun s => (1+(n:ℝ)^2) • coeff (fun x => (phaseNonlin (angle m (θ s)) x:ℂ)) n
  have c : Continuous F := continuous_weighted_coeff (u:=fun s => phaseNonlin (angle m (θ s)))
    p.nonlin_cont n
  have b (s : ℝ) (hs : s ∈ Icc 0 t) : ‖F s‖ ≤ (1+(n:ℝ)^2)*forcingCost K := by
    have e := he s ⟨hs.1,hs.2.trans ht.2⟩
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (forcing_coeff (p.smooth s) (p.periodic s) hk e.1 e.2 n)
      (by positivity)
  have gain : ‖RestartDuhamel.mode n F t‖ ≤ (if n=0 then h*forcingCost K else 0) + 2*forcingCost K*(1/(n:ℝ)^2) :=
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
theorem Pathway.spectral_bound (p : Pathway h m θ) {K : ℝ} (hk : 1 ≤ K)
    (he : ∀ t ∈ Icc 0 h, allowance m (θ t) ≤ K ∧ jetEn 2 (θ t) ≤ K)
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

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.forcing_coeff
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.data_duhamel
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.spectral_bound

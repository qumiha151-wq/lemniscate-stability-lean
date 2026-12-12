import LengthGrowth.ActualFlow.ScaleCoeff
import LengthGrowth.ActualFlow.ScaleJets

/-! Endpoint coefficients under a length change. The transition region is
fixed in the reference coordinate. Its spatial derivative contributes one
inverse dilation factor. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

variable {L b c : ℝ}

theorem core_stretch (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (x : ℝ) :
    core (L+b) (stretch L b * x) = core L x := by
  unfold core cutoff
  rw [← stretch_mul hL b, mul_left_comm (4:ℝ) (stretch L b),
    mul_div_mul_left _ _ (stretch_pos hL hb).ne']

theorem core_stretch_deriv (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (x : ℝ) :
    deriv (core (L+b)) (stretch L b*x) = deriv (core L) x * (stretch L b)⁻¹ := by
  have h₁ := ((core_smooth (L+b)).differentiable (by simp) (stretch L b * x)).hasDerivAt
  have hs : HasDerivAt (fun y => stretch L b * y) (stretch L b) x := by
    simpa using! (hasDerivAt_id' x).const_mul (stretch L b)
  have hd := (h₁.comp x hs).deriv
  rw [show (core (L+b)) ∘ (fun y => stretch L b * y) = core L from
    funext (core_stretch hL hb)] at hd
  rw [hd, mul_inv_cancel_right₀ (stretch_pos hL hb).ne']

theorem truncated_stretch_deriv (a : Profile) (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (x : ℝ) :
    deriv (truncated a (L+b)) (stretch L b*x) =
      deriv (core L) x * ((stretch L b)⁻¹ * (a.k (stretch L b*x) - 1)) +
      core L x * deriv a.k (stretch L b*x) := by
  have hd := ((core_smooth (L+b)).differentiable (by simp) (stretch L b * x)).hasDerivAt
  have hk := (a.smooth.1.differentiable (by simp) (stretch L b * x)).hasDerivAt
  have he := ((hd.mul (hk.sub_const 1)).const_add 1).deriv
  simp only [Pi.mul_apply] at he
  unfold truncated
  rw [he, core_stretch_deriv hL hb, core_stretch hL hb]
  ring

private theorem row_lip {a : Profile} (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x ∈ Icc (0:ℝ) L,
        let s := stretch L b*x
        let t := stretch L c*x
        let e := C * |b-c| * Real.exp (-(1/16)*x)
        |(a.k s - 1) - (a.k t - 1)| ≤ e ∧
        |(stretch L b)⁻¹ * (a.k s - 1) - (stretch L c)⁻¹ * (a.k t - 1)| ≤ e ∧
        |deriv a.k s - deriv a.k t| ≤ e := by
  obtain ⟨C,hC,hj⟩ := front_jet_decay h
  have hk : ContDiff ℝ 2 a.k := contDiff_infty.mp a.smooth.1 2
  have hf : ContDiff ℝ 1 (fun s => a.k s - 1) := (hk.of_le (by norm_num)).sub contDiff_const
  have hg : ContDiff ℝ 1 (deriv a.k) := hk.deriv'
  have h₀ := hj 0 (by decide)
  have h₁ := hj 1 (by decide)
  have h₂ := hj 2 (by decide)
  rw [iteratedDeriv_zero] at h₀
  rw [iteratedDeriv_one, deriv_sub_const_fun] at h₁
  rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_sub_const_fun] at h₂
  have hf' : deriv (fun s => a.k s - 1) = deriv a.k := deriv_sub_const_fun _
  refine ⟨144*C, by positivity, fun {L b c} hL hb hc x hx => ?_⟩
  have hu := scale_coeff_lip hf hC.le h₀ (by rw [hf']; exact h₁) hL hb hc hx
  have hv := scale_coeff_lip hg hC.le h₁ h₂ hL hb hc hx
  dsimp only
  exact ⟨by simpa only [pow_zero, one_mul] using hu 0 (by decide),
    by simpa only [pow_one] using hu 1 (by decide),
    by simpa only [pow_zero, one_mul] using hv 0 (by decide)⟩

theorem end_rows_decay {a : Profile} (h : Matching.Front a) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L b c : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x ∈ Icc (0:ℝ) L, ∀ j : ℕ, j ≤ 1 →
      |iteratedDeriv j (truncated a (L+b)) (stretch L b*x) -
        iteratedDeriv j (truncated a (L+c)) (stretch L c*x)| ≤
        D * |b-c| * Real.exp (-(1/16)*x) := by
  obtain ⟨C,hC,hj⟩ := row_lip h
  let N : ℝ := 4^4 * (1 + bound)
  have hN : 0 ≤ N := by have := bound_nonneg; unfold N; positivity
  refine ⟨(N+1)*C, by positivity, fun {L b c} hL hb hc x hx j hj₁ => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := hj hL hb hc x hx
  have hk : |core L x| ≤ 1 := by rw [abs_of_nonneg (core_nonneg L x)]; exact core_le_one _ _
  have hd : |deriv (core L) x| ≤ N := by
    have he := core_jet_bound hL (i := 1) (by decide) x
    rwa [iteratedDeriv_one, deriv_sub_const_fun] at he
  interval_cases j
  · rw [iteratedDeriv_zero, iteratedDeriv_zero, truncated, truncated,
      core_stretch hL hb, core_stretch hL hc, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    refine ((mul_le_of_le_one_left (abs_nonneg _) hk).trans h₀).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC.le (le_add_of_nonneg_left hN)) (abs_nonneg _)) (Real.exp_pos _).le
  · rw [iteratedDeriv_one, iteratedDeriv_one, truncated_stretch_deriv a hL hb,
      truncated_stretch_deriv a hL hc, add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (core L x)]
    exact (add_le_add (mul_le_mul hd h₁ (abs_nonneg _) hN)
      ((mul_le_of_le_one_left (abs_nonneg _) hk).trans h₂)).trans_eq (by ring)

theorem end_rows {a : Profile} (h : Matching.Front a) :
    ∃ D : ℝ, 0 < D ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x ∈ Icc (0:ℝ) L, ∀ j : ℕ, j ≤ 1 →
      |iteratedDeriv j (truncated a (L+b)) (stretch L b*x) -
        iteratedDeriv j (truncated a (L+c)) (stretch L c*x)| ≤ D * |b-c| := by
  obtain ⟨D,hD,hj⟩ := end_rows_decay h
  refine ⟨D,hD,fun {L b c} hL hb hc x hx j h₁ => ?_⟩
  exact (hj (by linarith : 1 ≤ L) hb hc x hx j h₁).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [hx.1])))

#print axioms end_rows_decay
#print axioms end_rows

end LengthGrowth.RotatingFront.Rows.Join

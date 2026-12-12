import LengthGrowth.ActualFlow.ScaleJets

/-! Uniform estimates for the tangential velocity of a truncated front.
The integrated part of the velocity loses at most one factor of the length. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

theorem truncated_jet_compare {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ n : ℕ, n ≤ 4 → ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv n (truncated a L) x| ≤ M ∧ |iteratedDeriv n a.k x| ≤ M ∧
      |iteratedDeriv n (truncated a L) x - iteratedDeriv n a.k x| ≤
        M * Real.exp (-(1/64)*L) := by
  obtain ⟨C,hC,hj⟩ := front_jet_decay h
  obtain ⟨D,hD,hd⟩ := truncated_jet_decay h
  refine ⟨D+(C+1),by positivity,fun L hL n hn x hx => ?_⟩
  have hu := (hj n hn x hx).trans
    (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by linarith)))
  have hk : |iteratedDeriv n a.k x| ≤ C+1 := by
    rcases n with _|m
    · rw [iteratedDeriv_zero] at hu ⊢
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1],by linarith [(abs_le.mp hu).2]⟩
    · rw [iteratedDeriv_succ',deriv_sub_const_fun,← iteratedDeriv_succ'] at hu
      exact hu.trans (le_add_of_nonneg_right zero_le_one)
  have he := hd L hL n hn x hx
  rw [iteratedDeriv_sub (contDiff_infty.mp (truncated_smooth a L) n).contDiffAt
    (contDiff_infty.mp a.smooth.1 n).contDiffAt] at he
  have hb := he.trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by linarith)))
  refine ⟨?_,hk.trans (le_add_of_nonneg_left hD.le),he.trans ?_⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1,(abs_le.mp hk).1],
      by linarith [(abs_le.mp hb).2,(abs_le.mp hk).2]⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem flux_pair {u v p q B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hu : |u| ≤ B) (hv : |v| ≤ B) (hd : |u-v| ≤ δ)
    (hp : |p| ≤ B) (hq : |q| ≤ B) (he : |p-q| ≤ δ) :
    |-u*p - -v*q| ≤ (2*B + 2*B^3)*δ ∧
    |(p^2 + (1-u^4)/2) - (q^2 + (1-v^4)/2)| ≤ (2*B + 2*B^3)*δ := by
  have h₁ : |p^2-q^2| ≤ δ*2*B := by
    have h := abs_pow_sub_pow_le p q 2
    norm_num at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num))
      (max_le hp hq) (by positivity) (by positivity))
  have h₂ : |u^4-v^4| ≤ δ*4*B^3 := by
    have h := abs_pow_sub_pow_le u v 4
    norm_num at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hd (by norm_num))
      (pow_le_pow_left₀ (by positivity) (max_le hu hv) 3) (by positivity) (by positivity))
  constructor
  · rw [show -u*p - -v*q = -(u-v)*p - v*(p-q) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_neg,abs_mul]
    refine (add_le_add (mul_le_mul hd hp (abs_nonneg _) hδ)
      (mul_le_mul hv he (abs_nonneg _) hB)).trans ?_
    nlinarith [mul_nonneg (pow_nonneg hB 3) hδ]
  · rw [show (p^2 + (1-u^4)/2) - (q^2 + (1-v^4)/2) =
      (p^2-q^2) - (u^4-v^4)/2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith

private theorem drift_compare {u v : ℝ → ℝ} {B δ x : ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hx : 0 ≤ x)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, n ≤ 1 →
      |iteratedDeriv n u t| ≤ B ∧ |iteratedDeriv n v t| ≤ B ∧
      |iteratedDeriv n u t - iteratedDeriv n v t| ≤ δ) :
    |Quarter.G u x - Quarter.G v x| ≤ (2*B + 2*B^3)*δ*(1+x) := by
  let F := fun (k : ℝ → ℝ) (t : ℝ) => (deriv k t)^2 + (1 - (k t)^4)/2
  let C := (2*B + 2*B^3)*δ
  have bounds : ∀ t : ℝ, 0 ≤ t →
      |-u t*deriv u t - -v t*deriv v t| ≤ C ∧ |F u t - F v t| ≤ C := by
    intro t ht
    have h₀ := h t ht 0 (by decide)
    have h₁ := h t ht 1 le_rfl
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₀ h₁
    exact flux_pair hB hδ h₀.1 h₀.2.1 h₀.2.2 h₁.1 h₁.2.1 h₁.2.2
  have integ (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) :
      IntervalIntegrable (F k) volume 0 x := by
    have cd := hk.continuous_deriv (by simp)
    have ck := hk.continuous
    exact (show Continuous (F k) by unfold F; fun_prop).intervalIntegrable _ _
  have hi : |(∫ r in (0:ℝ)..x, F u r) - (∫ r in (0:ℝ)..x, F v r)| ≤ C*x := by
    rw [← intervalIntegral.integral_sub (integ u hu) (integ v hv),← Real.norm_eq_abs]
    have e : C*x = C*|x-0| := by rw [sub_zero,abs_of_nonneg hx]
    rw [e]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Real.norm_eq_abs]
    have ht' : t ∈ Icc 0 x := (uIcc_of_le hx) ▸ uIoc_subset_uIcc ht
    exact (bounds t ht'.1).2
  rw [Quarter.G,Quarter.G,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (bounds x hx).1 hi).trans_eq (by unfold C; ring))

theorem truncated_drift {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ x ∈ Icc (0:ℝ) L,
      |Quarter.G (truncated a L) x - a.G x| ≤ M * (1+L) * Real.exp (-(1/64)*L) := by
  obtain ⟨B,hB,hj⟩ := truncated_jet_compare h
  refine ⟨(2*B + 2*B^3)*B,by positivity,fun L hL x hx => ?_⟩
  rw [← h.G_formula]
  refine (drift_compare (truncated_smooth a L) a.smooth.1 hB.le
    (δ := B * Real.exp (-(1/64)*L)) (by positivity) hx.1
    (fun t ht n hn => hj L hL n (by omega) t ht)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hx.2 1) (by positivity)).trans_eq ?_
  ring

theorem truncated_speed {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L →
      |Quarter.G (truncated a L) L + a.w| ≤ M * (1+L) * Real.exp (-(1/64)*L) := by
  obtain ⟨B,hB,hg⟩ := truncated_drift h
  obtain ⟨K,hK⟩ := h.exponential_jet 0
  refine ⟨B+|K|,by positivity,fun L hL => ?_⟩
  have h₀ := zero_le_one.trans hL
  have he := hK L h₀
  rw [Finset.range_zero,Finset.sum_empty,add_zero] at he
  have h₁ : |a.G L + a.w| ≤ |K| * (1+L)*Real.exp (-(1/64)*L) := by
    refine (le_trans (le_add_of_nonneg_left (abs_nonneg _)) he).trans ?_
    exact mul_le_mul ((le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith)))
      (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
  rw [show Quarter.G (truncated a L) L + a.w =
    (Quarter.G (truncated a L) L - a.G L) + (a.G L + a.w) by ring,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hg L hL L ⟨h₀,le_rfl⟩) h₁)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_jet_compare
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_drift
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_speed

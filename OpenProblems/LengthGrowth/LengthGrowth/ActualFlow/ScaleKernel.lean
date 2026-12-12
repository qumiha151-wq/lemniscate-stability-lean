import LengthGrowth.ActualFlow.ScaleCoeff

/-! The Volterra kernel on 0 ≤ y ≤ x. Dilation includes the Jacobian of the inner
integral. Only the factor at x is localized, since the factor at y tends to one. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
open Matching Tail

def smoothKernel (a : Profile) (x y : ℝ) : ℝ :=
  -2 * deriv a.k x * (deriv (deriv a.k) y + (a.k y)^3)

def dilatedKernel (a : Profile) (L b x y : ℝ) : ℝ :=
  let m := stretch L b
  m * smoothKernel a (m*x) (m*y)

variable {a : Profile}

private theorem outer_decay (h : Front a) : Quarter.Decays (deriv a.k) := by
  rw [a.k_first]
  exact h.observed_decay (g := fun z => z 1) (by fun_prop) rfl

private theorem inner_decay (h : Front a) :
    Quarter.Decays (fun y => deriv (deriv a.k) y + (a.k y)^3 - 1) := by
  let g : State → ℝ := fun z => z 2 + z 0^3/2 - 1
  have hg : g (equilibrium a.w) = 0 := by
    change (1:ℝ)/2 + 1^3/2 - 1 = 0
    norm_num
  have he : (fun y => deriv (deriv a.k) y + (a.k y)^3 - 1) =
      (fun y => g (profileState a y)) := by
    funext y
    rw [a.k_second]
    change a.F y - a.k y^3/2 + a.k y^3 - 1 = a.F y + a.k y^3/2 - 1
    ring
  rw [he]
  exact h.observed_decay (g := g) (by unfold g; fun_prop) hg

private theorem outer_bound (h : Front a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x →
      |deriv a.k x| ≤ M * Real.exp (-(1/8)*x) := by
  obtain ⟨M, hb⟩ := outer_decay h 0
  simp only [iteratedDeriv_zero] at hb
  exact ⟨M, by simpa using (abs_nonneg _).trans (hb 0 le_rfl), hb⟩

theorem smoothKernel_decay (h : Front a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |smoothKernel a x y| ≤ C * Real.exp (-(1/8)*x) := by
  obtain ⟨M, hM, hp⟩ := outer_bound h
  obtain ⟨K, hK, hg⟩ := h.bounded_coefficient
  refine ⟨2*M*K, by positivity, fun x y hx hy => ?_⟩
  rw [smoothKernel, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hp x hx) (by norm_num : (0:ℝ) ≤ 2))
    (hg y hy) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem kernel_product {m n p q g r δ e M K P G : ℝ}
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hd : 0 ≤ δ) (he : 0 ≤ e)
    (hm : |m| ≤ 2) (hmn : |m-n| ≤ δ)
    (hq : |q| ≤ M * e) (hpq : |p-q| ≤ P * δ * e)
    (hg : |g| ≤ K) (hr : |r| ≤ K) (hgr : |g-r| ≤ G * δ) :
    |m * (-2*p*g) - n * (-2*q*r)| ≤
      (4*P*K + 4*M*G + 2*M*K) * δ * e := by
  rw [show m * (-2*p*g) - n * (-2*q*r) =
      -2 * (m*(p-q)*g + m*q*(g-r) + (m-n)*q*r) by ring,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ : |m*(p-q)*g| ≤ 2*(P*δ*e)*K := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hm hpq (abs_nonneg _) (by norm_num)) hg
      (abs_nonneg _) (by positivity)
  have h₂ : |m*q*(g-r)| ≤ 2*(M*e)*(G*δ) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hm hq (abs_nonneg _) (by norm_num)) hgr
      (abs_nonneg _) (by positivity)
  have h₃ : |(m-n)*q*r| ≤ δ*(M*e)*K := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hmn hq (abs_nonneg _) hd) hr
      (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem scale_kernel_lip (h : Front a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L b c x y : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      x ∈ Icc 0 L → y ∈ Icc 0 x →
      |dilatedKernel a L b x y - dilatedKernel a L c x y| ≤
        C * |b-c| * Real.exp (-(1/16)*x) := by
  obtain ⟨M, hM, hp⟩ := outer_bound h
  obtain ⟨K, hK, hg⟩ := h.bounded_coefficient
  have op : ContDiff ℝ 1 (deriv a.k) := by
    rw [a.k_first]
    exact a.smooth.2.1.of_le (by simp)
  have og : ContDiff ℝ 1 (fun y => deriv (deriv a.k) y + (a.k y)^3 - 1) := by
    rw [a.k_second]
    have hk : ContDiff ℝ 1 a.k := a.smooth.1.of_le (by simp)
    have hf : ContDiff ℝ 1 a.F := a.smooth.2.2.1.of_le (by simp)
    fun_prop
  obtain ⟨P, hP, _, dp⟩ := scale_coeff op (outer_decay h)
  obtain ⟨G, hG, _, dg⟩ := scale_coeff og (inner_decay h)
  refine ⟨4*P*K + 4*M*G + 2*M*K, by positivity, ?_⟩
  intro L b c x y hL hb hc hx hy
  have hyL : y ∈ Icc 0 L := ⟨hy.1, hy.2.trans hx.2⟩
  have hs : |stretch L b| ≤ 2 := by
    rw [abs_of_pos (stretch_pos hL hb)]
    linarith [stretch_le hL hb]
  have hd : |stretch L b - stretch L c| ≤ |b-c| := by
    rw [stretch_diff hL]
    exact div_le_self (abs_nonneg _) hL
  have hq : |deriv a.k (stretch L c * x)| ≤ M * Real.exp (-(1/16)*x) := by
    apply (hp _ (stretch_maps hL hc hx).1).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right (stretch_ge hL hc) hx.1])) hM
  have hpq := dp hL hb hc hx 0 (by decide)
  have hgr := dg hL hb hc hyL 0 (by decide)
  simp only [pow_zero, one_mul, sub_sub_sub_cancel_right] at hpq hgr
  exact kernel_product hM hP.le (abs_nonneg _) (Real.exp_pos _).le
    hs hd hq hpq (hg _ (stretch_maps hL hb hyL).1) (hg _ (stretch_maps hL hc hyL).1)
    (hgr.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith [hy.1]))))

theorem scale_kernel (h : Front a) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {L b x y : ℝ}, 1 ≤ L → |b| ≤ 1/2 → x ∈ Icc 0 L → y ∈ Icc 0 x →
        |dilatedKernel a L b x y - core L x * smoothKernel a x y| ≤
          C * (|b| + Real.exp (-(1/128)*L)) * Real.exp (-(1/16)*x)) ∧
      (∀ {L b c x y : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
        x ∈ Icc 0 L → y ∈ Icc 0 x →
        |dilatedKernel a L b x y - dilatedKernel a L c x y| ≤
          C * |b-c| * Real.exp (-(1/16)*x)) := by
  obtain ⟨A, hA, hd⟩ := scale_kernel_lip h
  obtain ⟨B, hB, hs⟩ := smoothKernel_decay h
  let C := A + B + 1
  have ha : A ≤ C := by unfold C; linarith
  have hb' : B ≤ C := by unfold C; linarith
  refine ⟨C, by unfold C; positivity, ?_, ?_⟩
  · intro L b x y hL hb hx hy
    have hshift : |dilatedKernel a L b x y - smoothKernel a x y| ≤
        A * |b| * Real.exp (-(1/16)*x) := by
      simpa only [dilatedKernel, stretch, zero_div, add_zero, one_mul, sub_zero] using
        hd hL hb (c := 0) (by norm_num) hx hy
    have htail := core_coeff_tail (f := fun z => smoothKernel a z y)
      hB (fun z hz => hs z y hz hy.1) hL hx.1
    refine (abs_sub_le _ (smoothKernel a x y) _).trans ((add_le_add hshift htail).trans ?_)
    rw [mul_add C |b|, add_mul (C*|b|)]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le) (Real.exp_pos _).le)
  · intro L b c x y hL hb hc hx hy
    exact (hd hL hb hc hx hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (Real.exp_pos _).le)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.smoothKernel_decay
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_kernel_lip
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_kernel

import LengthGrowth.ActualFlow.ArcTruncate
import LengthGrowth.ActualFlow.ScaleStretch

/-! The truncation error and its first four spatial derivatives are
uniformly exponentially small. The length derivative obeys the same
bound; no rescaling of the spatial coordinate is used here. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

theorem core_smooth (L : ℝ) : ContDiff ℝ ∞ (core L) :=
  (cutoff_smooth L).comp (contDiff_const.mul contDiff_id)

theorem truncated_smooth (a : Profile) (L : ℝ) : ContDiff ℝ ∞ (truncated a L) :=
  contDiff_const.add ((core_smooth L).mul (a.smooth.1.sub contDiff_const))

theorem truncated_length_deriv (a : Profile) {L : ℝ} (hL : 1 ≤ L) (x : ℝ) :
    HasDerivAt (fun l => truncated a l x) (rate L 1 (4*x) * (a.k x - 1)) L :=
  ((cutoff_time (L := fun l => l) (t := L) hL (hasDerivAt_id' L) (4*x)).mul_const
    (a.k x-1)).const_add 1

theorem front_jet_decay {a : Profile} (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≤ 4 → ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv n (fun y => a.k y - 1) x| ≤ C * Real.exp (-(1/8)*x) := by
  obtain ⟨K,hK⟩ := h.exponential_jet 4
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun n hn x hx => ?_⟩
  have h₀ := (hK x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.exp_pos _).le)
  rcases n with _|m
  · rw [iteratedDeriv_zero]
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) h₀)
  · rw [iteratedDeriv_succ',deriv_sub_const_fun,← iteratedDeriv_succ']
    have hm : m ∈ Finset.range 4 := Finset.mem_range.mpr hn
    refine le_trans ?_ h₀
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    exact Finset.single_le_sum (f := fun i => |iteratedDeriv (i+1) a.k x|)
      (fun _ _ => abs_nonneg _) hm

theorem core_jet_bound {L : ℝ} (hL : 1 ≤ L) {i : ℕ} (hi : i ≤ 4) (x : ℝ) :
    |iteratedDeriv i (fun y => core L y - 1) x| ≤ 4^4 * (1 + bound) := by
  have hb := bound_nonneg
  rcases i with _|n
  · rw [iteratedDeriv_zero,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (core_le_one L x))]
    linarith [core_nonneg L x]
  · rw [iteratedDeriv_succ',deriv_sub_const_fun,← iteratedDeriv_succ']
    unfold core
    rw [iteratedDeriv_comp_const_mul (contDiff_infty.mp (cutoff_smooth L) (n+1)) 4,abs_mul,
      abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi)
      ((cutoff_bound hL (4*x) hi).trans ((div_le_self hb (one_le_pow₀ hL)).trans
        (le_add_of_nonneg_left zero_le_one))) (abs_nonneg _) (by positivity)

private theorem product_bound {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf' : ∀ i : ℕ, i ≤ 4 → |iteratedDeriv i f x| ≤ A)
    (hg' : ∀ i : ℕ, i ≤ 4 → |iteratedDeriv i g x| ≤ B) {n : ℕ} (hn : n ≤ 4) :
    |iteratedDeriv n (f*g) x| ≤ 2^4 * (A*B) := by
  rw [iteratedDeriv_mul (contDiff_infty.mp hf n).contDiffAt
    (contDiff_infty.mp hg n).contDiffAt]
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
    simpa only [one_pow,one_mul,one_add_one_eq_two] using (add_pow (1:ℝ) 1 n).symm
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(A*B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hf' i (hin.trans hn))
        (hg' _ ((Nat.sub_le _ _).trans hn)) (abs_nonneg _) hA) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,hs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hA hB)

theorem truncated_jet_zero (a : Profile) {L x : ℝ} (hL : 1 ≤ L) (hx : x ≤ L/8)
    (n : ℕ) : iteratedDeriv n (truncated a L - a.k) x = 0 := by
  have he : truncated a L - a.k =ᶠ[𝓝 x] 0 := by
    filter_upwards [gt_mem_nhds (show x < 11*L/80 by linarith)] with y hy
    rw [Pi.sub_apply,truncated,core,cutoff_one hL (show 4*y ≤ 11*L/20 by linarith),
      one_mul,add_sub_cancel,sub_self]
    rfl
  rw [he.iteratedDeriv_eq n]
  simp

theorem truncated_jet_decay {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ n : ℕ, n ≤ 4 → ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv n (truncated a L - a.k) x| ≤ M * Real.exp (-(1/64)*L) := by
  obtain ⟨C,hC,hj⟩ := front_jet_decay h
  have hb := bound_nonneg
  refine ⟨2^4 * (4^4 * (1+bound) * C),by positivity,fun L hL n hn x hx => ?_⟩
  rcases le_total x (L/8) with ht|ht
  · rw [truncated_jet_zero a hL ht,abs_zero]
    positivity
  have eq : truncated a L - a.k = (fun y => core L y - 1) * (fun y => a.k y - 1) := by
    funext y
    rw [Pi.sub_apply,Pi.mul_apply,truncated]
    ring
  rw [eq]
  have hf : ContDiff ℝ ∞ (fun y => core L y - 1) := (core_smooth L).sub contDiff_const
  have hg : ContDiff ℝ ∞ (fun y => a.k y - 1) := a.smooth.1.sub contDiff_const
  refine (product_bound hf hg (A := 4^4 * (1+bound)) (B := C * Real.exp (-(1/8)*x))
    (by positivity) (by positivity) (fun _ hi => core_jet_bound hL hi x)
    (fun i hi => hj i hi x hx) hn).trans ?_
  rw [← mul_assoc (4^4 * (1+bound)) C, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem truncated_rate_decay {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ x : ℝ, 0 ≤ x →
      |rate L 1 (4*x) * (a.k x-1)| ≤ M * Real.exp (-(1/64)*L) := by
  obtain ⟨C,hC,hj⟩ := front_jet_decay h
  have hb := bound_nonneg
  refine ⟨(1+bound) * C,by positivity,fun L hL x hx => ?_⟩
  rcases le_total x (L/8) with ht|ht
  · rw [rate_out hL 1 (Or.inl (show 4*x ≤ 11*L/20 by linarith)),zero_mul,abs_zero]
    positivity
  have hr : |rate L 1 (4*x)| ≤ 1+bound := by
    refine (rate_bound hL 1 (4*x)).trans ?_
    rw [abs_one,one_mul]
    exact (div_le_self hb hL).trans (le_add_of_nonneg_left zero_le_one)
  have he := hj 0 (by decide) x hx
  rw [iteratedDeriv_zero] at he
  rw [abs_mul,mul_assoc]
  exact mul_le_mul hr (he.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) hC.le)) (abs_nonneg _) (by positivity)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_smooth
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_length_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_jet_decay
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_rate_decay

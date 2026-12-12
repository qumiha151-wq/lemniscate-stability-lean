import LengthGrowth.ActualFlow.ScaleDrift

/-! A uniform residual estimate for the moving truncated front.
Only the integral in the velocity incurs a factor of the length. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

theorem truncated_drift_bound {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ x ∈ Icc (0:ℝ) L,
      |Quarter.G (truncated a L) x| ≤ M ∧ |a.G x| ≤ M := by
  obtain ⟨D,hD,hd⟩ := truncated_drift h
  obtain ⟨K,hK⟩ := h.exponential_jet 0
  refine ⟨64 * D + (|K| + |a.w|),by positivity,fun L hL x hx => ?_⟩
  have hk := hK x hx.1
  rw [Finset.range_zero,Finset.sum_empty,add_zero] at hk
  have hb : |a.G x + a.w| ≤ |K| := by
    refine (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hk).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg K) (Real.exp_le_one_iff.mpr (by linarith [hx.1])))
  have hg : |a.G x| ≤ |K| + |a.w| := by
    simpa only [add_sub_cancel_right] using
      (abs_sub (a.G x + a.w) a.w).trans (add_le_add_left hb |a.w|)
  have hc : (1+L) * Real.exp (-(1/64)*L) ≤ 64 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((1/64)*L)]
  have he : |Quarter.G (truncated a L) x - a.G x| ≤ 64 * D := by
    refine (hd L hL x hx).trans ?_
    rw [mul_assoc,mul_comm 64]
    exact mul_le_mul_of_nonneg_left hc hD.le
  exact ⟨by simpa only [sub_add_cancel] using
    (abs_add_le (Quarter.G (truncated a L) x - a.G x) (a.G x)).trans (add_le_add he hg),
    hg.trans (le_add_of_nonneg_left (by positivity))⟩

/-- Bounded pairs whose difference has the indicated decay, uniformly on
the growing intervals. Multiplication preserves a single factor of 1+L. -/
private def ClosePair (u v : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ x ∈ Icc (0:ℝ) L,
    |u L x| ≤ M ∧ |v L x| ≤ M ∧
    |u L x - v L x| ≤ M * (1+L) * Real.exp (-(1/64)*L)

namespace ClosePair

variable {f g u v : ℝ → ℝ → ℝ}

private theorem const (c : ℝ) : ClosePair (fun _ _ => c) (fun _ _ => c) := by
  refine ⟨|c|+1,by positivity,fun L hL _ _ => ?_⟩
  rw [sub_self,abs_zero]
  exact ⟨by linarith,by linarith,by positivity⟩

private theorem neg (h : ClosePair f g) :
    ClosePair (fun L x => -f L x) (fun L x => -g L x) := by
  obtain ⟨M,hM,hm⟩ := h
  refine ⟨M,hM,fun L hL x hx => ?_⟩
  rw [abs_neg,abs_neg,neg_sub_neg,abs_sub_comm]
  exact hm L hL x hx

private theorem add (h : ClosePair f g) (k : ClosePair u v) :
    ClosePair (fun L x => f L x + u L x) (fun L x => g L x + v L x) := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨N,hN,hn⟩ := k
  refine ⟨M+N,by positivity,fun L hL x hx => ?_⟩
  obtain ⟨hf,hg,ha⟩ := hm L hL x hx
  obtain ⟨hu,hv,hb⟩ := hn L hL x hx
  refine ⟨(abs_add_le _ _).trans (add_le_add hf hu),
    (abs_add_le _ _).trans (add_le_add hg hv),?_⟩
  rw [add_sub_add_comm,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private theorem sub (h : ClosePair f g) (k : ClosePair u v) :
    ClosePair (fun L x => f L x - u L x) (fun L x => g L x - v L x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

private theorem mul (h : ClosePair f g) (k : ClosePair u v) :
    ClosePair (fun L x => f L x * u L x) (fun L x => g L x * v L x) := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨N,hN,hn⟩ := k
  refine ⟨M*N+M*N,by positivity,fun L hL x hx => ?_⟩
  obtain ⟨hf,hg,ha⟩ := hm L hL x hx
  obtain ⟨hu,hv,hb⟩ := hn L hL x hx
  have hs : M*N ≤ M*N+M*N := le_add_of_nonneg_right (by positivity)
  rw [abs_mul,abs_mul]
  refine ⟨(mul_le_mul hf hu (abs_nonneg _) hM.le).trans hs,
    (mul_le_mul hg hv (abs_nonneg _) hM.le).trans hs,?_⟩
  rw [show f L x * u L x - g L x * v L x =
    (f L x - g L x)*u L x + g L x*(u L x - v L x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hu (abs_nonneg _) (by positivity))
    (mul_le_mul hg hb (abs_nonneg _) hM.le)).trans_eq (by ring)

private theorem pow (h : ClosePair f g) (n : ℕ) :
    ClosePair (fun L x => f L x ^ n) (fun L x => g L x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end ClosePair

private theorem jet_pair {a : Profile} (h : Matching.Front a) (n : ℕ) (hn : n ≤ 4) :
    ClosePair (fun L x => iteratedDeriv n (truncated a L) x)
      (fun _ x => iteratedDeriv n a.k x) := by
  obtain ⟨M,hM,hm⟩ := truncated_jet_compare h
  refine ⟨M,hM,fun L hL x hx => ?_⟩
  obtain ⟨hu,hv,hd⟩ := hm L hL n hn x hx.1
  exact ⟨hu,hv,hd.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hM.le (by linarith)) (Real.exp_pos _).le)⟩

private theorem drift_pair {a : Profile} (h : Matching.Front a) :
    ClosePair (fun L x => Quarter.G (truncated a L) x) (fun _ x => Quarter.G a.k x) := by
  rw [h.G_formula]
  obtain ⟨D,hD,hd⟩ := truncated_drift h
  obtain ⟨B,hB,hb⟩ := truncated_drift_bound h
  refine ⟨B+D,by positivity,fun L hL x hx => ?_⟩
  obtain ⟨hu,hv⟩ := hb L hL x hx
  exact ⟨hu.trans (le_add_of_nonneg_right hD.le),hv.trans (le_add_of_nonneg_right hD.le),
    (hd L hL x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity))
      (Real.exp_pos _).le)⟩

theorem truncated_B {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ x ∈ Icc (0:ℝ) L,
      |Quarter.B (truncated a L) x| ≤ M * (1+L) * Real.exp (-(1/64)*L) := by
  have k := jet_pair h 0 (by decide)
  have p := jet_pair h 1 (by decide)
  have q := jet_pair h 2 (by decide)
  have r := jet_pair h 4 le_rfl
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at k p q r
  have a₂ := ((ClosePair.const (5/2)).mul (k.pow 2)).mul q
  have a₃ := ((ClosePair.const 3).mul k).mul (p.pow 2)
  have a₅ := (ClosePair.const (1/2)).mul (k.pow 5)
  have a₁ := (ClosePair.const (1/2)).mul k
  have ag := (drift_pair h).mul p
  have cmp : ClosePair (fun L x => Quarter.B (truncated a L) x)
      (fun _ x => Quarter.B a.k x) :=
    (((((r.neg.sub a₂).sub a₃).sub a₅).add a₁).add ag)
  obtain ⟨M,hM,hm⟩ := cmp
  refine ⟨M,hM,fun L hL x hx => ?_⟩
  simpa only [h.stationary,Pi.zero_apply,sub_zero] using (hm L hL x hx).2.2

theorem truncated_residual {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, 1 ≤ L → ∀ x ∈ Icc (0:ℝ) L,
      |Quarter.B (truncated a L) x +
        Quarter.G (truncated a L) L * rate L 1 (4*x) * (a.k x-1)| ≤
        M * (1+L) * Real.exp (-(1/64)*L) := by
  obtain ⟨B,hB,hb⟩ := truncated_B h
  obtain ⟨D,hD,hd⟩ := truncated_drift_bound h
  obtain ⟨C,hC,hc⟩ := truncated_rate_decay h
  refine ⟨B+D*C,by positivity,fun L hL x hx => ?_⟩
  have hg := (hd L hL L ⟨zero_le_one.trans hL,le_rfl⟩).1
  rw [add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hb L hL x hx) ?_)
  rw [mul_assoc (Quarter.G _ _),abs_mul]
  refine (mul_le_mul hg (hc L hL x hx.1) (abs_nonneg _) hD.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith))
    (Real.exp_pos _).le

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_drift_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_B
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_residual

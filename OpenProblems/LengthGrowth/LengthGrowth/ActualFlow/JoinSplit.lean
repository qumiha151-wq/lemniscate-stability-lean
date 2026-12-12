import LengthGrowth.ActualFlow.JoinCutoff

/-! A partition of unity for the two half-line responses on a moving interval. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def split (L x : ℝ) : ℝ := χ (x / L + 3/20)

theorem split_nonneg (L x : ℝ) : 0 ≤ split L x := χ_nonneg _
theorem split_le_one (L x : ℝ) : split L x ≤ 1 := χ_le_one _

section Partition

variable {L x : ℝ}

theorem split_one (hL : 1 ≤ L) (hx : x ≤ 9*L/20) : split L x = 1 := by
  have h : x/L ≤ 9/20 := (div_le_iff₀ (zero_lt_one.trans_le hL)).2 (by linarith)
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem split_zero (hL : 1 ≤ L) (hx : 11*L/20 ≤ x) : split L x = 0 := by
  have h : 11/20 ≤ x/L := (le_div_iff₀ (zero_lt_one.trans_le hL)).2 (by linarith)
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem cutoff_split (hL : 1 ≤ L) (x : ℝ) :
    cutoff L x * split L x = split L x := by
  rcases le_total x (11*L/20) with hx | hx
  · rw [cutoff_one hL hx, one_mul]
  · rw [split_zero hL hx, mul_zero]

theorem cutoff_split_right (hL : 1 ≤ L) (x : ℝ) :
    cutoff L (L-x) * (1 - split L x) = 1 - split L x := by
  rcases le_total x (9*L/20) with hx | hx
  · rw [split_one hL hx, sub_self, mul_zero]
  · rw [cutoff_one hL (show L-x ≤ 11*L/20 by linarith), one_mul]

end Partition

section Joint

variable {L : ℝ → ℝ} (hc : Continuous L) (hL : ∀ t, 1 ≤ L t)
include hc hL

private theorem scaled_cont :
    Continuous (fun p : ℝ × ℝ => p.2 / L p.1) :=
  continuous_snd.div (hc.comp continuous_fst) fun p => (zero_lt_one.trans_le (hL p.1)).ne'

theorem split_cont :
    Continuous (fun p : ℝ × ℝ => split (L p.1) p.2) :=
  χ_smooth.continuous.comp ((scaled_cont hc hL).add continuous_const)

theorem cutoff_cont :
    Continuous (fun p : ℝ × ℝ => cutoff (L p.1) p.2) :=
  χ_smooth.continuous.comp (scaled_cont hc hL)

theorem cutoff_deriv_cont (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv n (cutoff (L p.1)) p.2) := by
  simp_rw [cutoff_deriv]
  have c := (contDiff_infty.mp χ_smooth n).continuous_iteratedDeriv' n
  exact (c.comp (scaled_cont hc hL)).div ((hc.comp continuous_fst).pow n)
    fun p => pow_ne_zero _ (zero_lt_one.trans_le (hL p.1)).ne'

theorem rate_cont (w : ℝ) :
    Continuous (fun p : ℝ × ℝ => rate (L p.1) w p.2) := by
  have c : Continuous (deriv χ) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_infty.mp χ_smooth 1).continuous_iteratedDeriv' 1
  have t : Continuous (fun p : ℝ × ℝ => w * p.2 / (L p.1)^2) :=
    (continuous_const.mul continuous_snd).div ((hc.comp continuous_fst).pow 2)
      fun p => pow_ne_zero _ (zero_lt_one.trans_le (hL p.1)).ne'
  exact t.neg.mul (c.comp (scaled_cont hc hL))

omit hL in
private theorem reverse_cont :
    Continuous (fun p : ℝ × ℝ => (p.1, L p.1 - p.2)) :=
  continuous_fst.prodMk ((hc.comp continuous_fst).sub continuous_snd)

theorem cutoff_cont_right :
    Continuous (fun p : ℝ × ℝ => cutoff (L p.1) (L p.1 - p.2)) :=
  (cutoff_cont hc hL).comp (reverse_cont hc)

theorem cutoff_deriv_cont_right (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv n (cutoff (L p.1)) (L p.1 - p.2)) :=
  (cutoff_deriv_cont hc hL n).comp (reverse_cont hc)

theorem rate_cont_right (w : ℝ) :
    Continuous (fun p : ℝ × ℝ => rate (L p.1) w (L p.1 - p.2)) :=
  (rate_cont hc hL w).comp (reverse_cont hc)

end Joint

#print axioms cutoff_split
#print axioms cutoff_split_right
#print axioms split_cont
#print axioms cutoff_cont_right
#print axioms cutoff_deriv_cont_right
#print axioms rate_cont_right

end LengthGrowth.RotatingFront.Rows.Join

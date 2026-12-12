import LengthGrowth.ActualFlow.JoinOps

/-! Localization of the compact term to the left core of a moving interval. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def core (L x : ℝ) : ℝ := cutoff L (4*x)

theorem core_nonneg (L x : ℝ) : 0 ≤ core L x := cutoff_nonneg L (4*x)
theorem core_le_one (L x : ℝ) : core L x ≤ 1 := cutoff_le_one L (4*x)

theorem gap_le (L x : ℝ) : |cutoff L x - core L x| ≤ 1 := by
  rw [abs_le]
  constructor
  · linarith [cutoff_nonneg L x, core_le_one L x]
  · linarith [core_nonneg L x, cutoff_le_one L x]

section Local

variable {L x : ℝ}

theorem core_one (hL : 1 ≤ L) (hx : x ≤ L/8) : core L x = 1 :=
  cutoff_one hL (show 4*x ≤ 11*L/20 by linarith)

theorem core_zero (hL : 1 ≤ L) (hx : L/5 ≤ x) : core L x = 0 :=
  cutoff_zero hL (show 3*L/4 ≤ 4*x by linarith)

theorem gap_zero (hL : 1 ≤ L) (hx : x ≤ L/8) : cutoff L x - core L x = 0 := by
  rw [core_one hL hx, cutoff_one hL (show x ≤ 11*L/20 by linarith), sub_self]

theorem core_left (hL : 1 ≤ L) (hx : core L x ≠ 0) : cutoff L x = 1 := by
  have h : x < L/5 := lt_of_not_ge (fun he => hx (core_zero hL he))
  exact cutoff_one hL (by linarith)

theorem core_cutoff (hL : 1 ≤ L) (x : ℝ) : core L x * cutoff L x = core L x := by
  by_cases h : core L x = 0
  · rw [h, zero_mul]
  rw [core_left hL h, mul_one]

theorem core_cutoff_right (hL : 1 ≤ L) (x : ℝ) : core L x * cutoff L (L-x) = 0 := by
  rcases le_total (L/5) x with h | h
  · rw [core_zero hL h, zero_mul]
  rw [cutoff_zero hL (show 3*L/4 ≤ L-x by linarith), mul_zero]

theorem core_deriv_right (hL : 1 ≤ L) (x : ℝ) (n : ℕ) :
    core L x * iteratedDeriv n (cutoff L) (L-x) = 0 := by
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn, iteratedDeriv_zero, core_cutoff_right hL]
  rcases le_total (L/5) x with h | h
  · rw [core_zero hL h, zero_mul]
  rw [cutoff_out hL (Or.inr (show 3*L/4 ≤ L-x by linarith)) (Nat.pos_of_ne_zero hn), mul_zero]

theorem core_deriv_left (hL : 1 ≤ L) (x : ℝ) {n : ℕ} (hn : 0 < n) :
    core L x * iteratedDeriv n (cutoff L) x = 0 := by
  rcases le_total (L/5) x with h | h
  · rw [core_zero hL h, zero_mul]
  rw [cutoff_out hL (Or.inl (show x ≤ 11*L/20 by linarith)) hn, mul_zero]

theorem core_rate_left (hL : 1 ≤ L) (w x : ℝ) : core L x * rate L w x = 0 := by
  rcases le_total (L/5) x with h | h
  · rw [core_zero hL h, zero_mul]
  rw [rate_out hL w (Or.inl (show x ≤ 11*L/20 by linarith)), mul_zero]

theorem core_rate_right (hL : 1 ≤ L) (w x : ℝ) : core L x * rate L w (L-x) = 0 := by
  rcases le_total (L/5) x with h | h
  · rw [core_zero hL h, zero_mul]
  rw [rate_out hL w (Or.inr (show 3*L/4 ≤ L-x by linarith)), mul_zero]

end Local

section Multiplier

variable {L : ℝ → ℝ} (hc : Continuous L) (hL : ∀ t, 1 ≤ L t)
include hc hL

theorem core_cont : Continuous (fun p : ℝ × ℝ => core (L p.1) p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => (p.1, 4*p.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  exact (cutoff_cont hc hL).comp h

theorem core_mult : Nonempty (Mult (fun t => core (L t)) 1) :=
  mult (fun t => core (L t)) (core_cont hc hL) zero_le_one (fun t x => by
    rw [abs_of_nonneg (core_nonneg _ _)]
    exact core_le_one _ _)

theorem gap_mult : Nonempty (Mult (fun t x => cutoff (L t) x - core (L t) x) 1) :=
  mult (fun t x => cutoff (L t) x - core (L t) x)
    ((cutoff_cont hc hL).sub (core_cont hc hL)) zero_le_one (fun t x => gap_le (L t) x)

end Multiplier

#print axioms core_cutoff
#print axioms core_deriv_right
#print axioms core_deriv_left
#print axioms gap_zero
#print axioms core_mult
#print axioms gap_mult

end LengthGrowth.RotatingFront.Rows.Join

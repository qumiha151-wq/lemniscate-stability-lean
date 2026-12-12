import LengthGrowth.ActualFlow.ModeInitial

/-! Half-open dyadic shells for the mixed sine frequencies. Each shell
of lower radius N is contained in the first N indices. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def modeShell (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => (N:ℝ) ≤ mode_freq i ∧ mode_freq i < 2*(N:ℝ)

theorem mem_modeShell {i N : ℕ} :
    i ∈ modeShell N ↔ (N:ℝ) ≤ mode_freq i ∧ mode_freq i < 2*(N:ℝ) := by
  rw [modeShell,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hp : 2*(i:ℝ) ≤ mode_freq i := by
    unfold mode_freq
    linarith [mul_le_mul_of_nonneg_left Real.two_le_pi (show 0 ≤ (i:ℝ) + 1/2 by positivity)]
  exact_mod_cast (show (i:ℝ) < N by linarith [h.2])

theorem card_modeShell (N : ℕ) : (modeShell N).card ≤ N :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

theorem mem_dyadic_modeShell {i n : ℕ} :
    i ∈ modeShell (2^n) ↔ (2:ℝ)^n ≤ mode_freq i ∧ mode_freq i < (2:ℝ)^(n+1) := by
  rw [mem_modeShell,Nat.cast_pow,Nat.cast_ofNat,pow_succ']

theorem unique_modeShell (i : ℕ) : ∃! n : ℕ, i ∈ modeShell (2^n) := by
  obtain ⟨n,hn⟩ := exists_nat_pow_near (mode_freq_ge i) (by norm_num : (1:ℝ) < 2)
  refine ⟨n,mem_dyadic_modeShell.mpr hn,?_⟩
  intro m hm
  obtain ⟨hl,hu⟩ := mem_dyadic_modeShell.mp hm
  apply le_antisymm
  · by_contra! h
    exact hn.2.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hl)
  · by_contra! h
    exact hu.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hn.1)

#print axioms mem_modeShell
#print axioms card_modeShell
#print axioms mem_dyadic_modeShell
#print axioms unique_modeShell

end LengthGrowth.RotatingFront.Rows.Join

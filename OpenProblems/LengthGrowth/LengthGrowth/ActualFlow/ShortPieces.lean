import LengthGrowth.ActualFlow.ShortBudget
import LengthGrowth.ActualFlow.ShortProfile

/-! Continuous gluing on the shooting mesh, including its two endpoints. -/

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Short
open Budget

private theorem mesh_mono : Monotone t := by
  intro i j hij
  have h : tick i ≤ tick j := by unfold tick; split_ifs <;> omega
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

private theorem pieces_prefix {E : Type} [NormedAddCommGroup E]
    (f : ℕ → ℝ → E) (hc : ∀ i, i < 64 → Continuous (f i))
    (glue : ∀ i, i < 63 → f i (t (i+1)) = f (i+1) (t (i+1)))
    (n : ℕ) (hn : n < 64) :
    ∃ G : ℝ → E, Continuous G ∧
      ∀ i, i ≤ n → ∀ s ∈ Icc (t i) (t (i+1)), G s = f i s := by
  induction n with
  | zero =>
    refine ⟨f 0, hc 0 hn, ?_⟩
    intro i hi s _
    rw [Nat.eq_zero_of_le_zero hi]
  | succ n ih =>
    obtain ⟨G, cG, hG⟩ := ih (by omega)
    have eq : G (t (n+1)) = f (n+1) (t (n+1)) :=
      (hG n le_rfl _ ⟨mesh_mono (Nat.le_succ n), le_rfl⟩).trans (glue n (by omega))
    refine ⟨fun s => if s ≤ t (n+1) then G s else f (n+1) s, ?_, ?_⟩
    · apply Continuous.if_le cG (hc _ hn) continuous_id continuous_const
      intro x h
      change x = t (n+1) at h
      exact h.symm ▸ eq
    · intro i hi s hs
      dsimp only
      rcases Nat.eq_or_lt_of_le hi with h | h
      · subst i
        split
        · rename_i h
          have hs' : s = t (n+1) := le_antisymm h hs.1
          rw [hs', eq]
        · rfl
      · rw [if_pos (hs.2.trans (mesh_mono (show i+1 ≤ n+1 by omega)))]
        exact hG i (by omega) s hs

/-- Join the 64 continuous paths into a single continuous path on the real
line, with constant continuation before the first node and after the last. -/
theorem pieces {E : Type} [NormedAddCommGroup E]
    (f : ℕ → ℝ → E) (hc : ∀ i, i < 64 → Continuous (f i))
    (glue : ∀ i, i < 63 → f i (t (i+1)) = f (i+1) (t (i+1))) :
    ∃ F : ℝ → E, Continuous F ∧
      (∀ i, i < 64 → ∀ s ∈ Icc (t i) (t (i+1)), F s = f i s) ∧
      (∀ s, s ≤ 0 → F s = F 0) ∧ ∀ s, 48 ≤ s → F s = F 48 := by
  obtain ⟨G, cG, hG⟩ := pieces_prefix f hc glue 63 (by decide)
  refine ⟨fun s => G (min 48 (max 0 s)),
    cG.comp (continuous_const.min (continuous_const.max continuous_id)), ?_, ?_, ?_⟩
  · intro i hi s hs
    have hlo : 0 ≤ s := (t_zero ▸ mesh_mono (Nat.zero_le i) : 0 ≤ t i).trans hs.1
    have hup : s ≤ 48 := hs.2.trans ((mesh_mono hi).trans_eq t_last)
    dsimp only
    rw [max_eq_right hlo, min_eq_right hup]
    exact hG i (by omega) s hs
  · intro s hs
    dsimp only
    rw [max_eq_left hs, max_self]
  · intro s hs
    dsimp only
    rw [max_eq_right (show 0 ≤ s by linarith), min_eq_left hs, max_eq_right (by norm_num),
      min_self]

/-- Derivatives transfer on each open interval without a matching derivative
assumption at the nodes. -/
theorem pieces_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ → E} {F : ℝ → E}
    (h : ∀ i, i < 64 → ∀ s ∈ Icc (t i) (t (i+1)), F s = f i s)
    {i : ℕ} (hi : i < 64) {s : ℝ} (hs : s ∈ Ioo (t i) (t (i+1)))
    {d : E} (hd : HasDerivAt (f i) d s) : HasDerivAt F d s := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  exact h i hi u (Ioo_subset_Icc_self hu)

#print axioms pieces
#print axioms pieces_deriv

end LengthGrowth.RotatingFront.Short

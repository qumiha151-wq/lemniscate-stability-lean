import SolitonClassification.InnerReserve

noncomputable section
open Filter Topology
namespace ClosedSimilarity.SlowStress.Inner.Bounds

variable {E : Type*} [NormedAddCommGroup E] {a b : ℕ → ℝ} {z : ℕ → E} (h : Bounds a b z)
include h

theorem gap {n : ℕ} (hn : 61 ≤ n) {j : ℕ} (hj : n ≤ j) :
    dist (z j) (z n) ≤ 2/(n:ℝ) + reserve b n := by
  suffices ∀ k ≥ n, dist (z k) (z n) + reserve b k ≤ 2/(n:ℝ) + reserve b n ∧
      dist (z (k+1)) (z n) + reserve b k ≤ 2/(n:ℝ) + reserve b n by
    exact (le_add_of_nonneg_right (reserve_pos (hn.trans hj) (h.posB _ (hn.trans hj)))).trans
      (this _ hj).1
  intro k hk
  induction k,hk using Nat.le_induction with
  | base =>
    have A := (h.control hn).1
    have B := (h.control hn).2.2.1
    have R := reserve_pos hn (h.posB n hn)
    constructor
    · rw [dist_self]
      exact add_le_add (by positivity) le_rfl
    · exact add_le_add ((h.next n hn).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))) le_rfl
  | succ k hk ih =>
    have H := hn.trans hk
    have A : a k ≤ 35/100 := by
      linarith only [(h.control H).1, reserve_pos H (h.posB _ H)]
    have d := h.drop H A
    have a0 := h.posA k H
    have b0 := h.posB k H
    have dec : reserve b (k+1) ≤ reserve b k :=
      (le_add_of_nonneg_right (by positivity)).trans d
    exact ⟨(add_le_add le_rfl dec).trans ih.2, by
      linarith only [dist_triangle (z (k+2)) (z k) (z n),d,h.change k H,ih.1]⟩

/-- Both parities have a common limit. A single algebraic estimate gives
the error to that limit and separates it from zero. -/
theorem first_mode [CompleteSpace E] :
    ∃ x : E, Tendsto z atTop (𝓝 x) ∧ 3/50 < ‖x‖ ∧
      ∀ n ≥ 61, dist x (z n) ≤ 2/(n:ℝ) + reserve b n := by
  have c : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (20/ε)
    let n : ℕ := m+61
    have hn : 61 ≤ n := by unfold n; omega
    have t : (61:ℝ) ≤ n := by exact_mod_cast hn
    have p : 0 < (n:ℝ)-1 := by linarith
    have hq : 20 / ((n:ℝ)-1) < ε := by
      rw [div_lt_iff₀ p,mul_comm]
      apply (div_lt_iff₀ hε).mp
      apply hm.trans
      unfold n
      push_cast
      linarith
    have q : 2 * (2/(n:ℝ) + reserve b n) < ε := by
      apply lt_of_le_of_lt _ hq
      have bn := (h.control hn).2.2.1
      have bn' := h.posB n hn
      have pn : 0 < (n:ℝ) := by linarith
      unfold reserve
      field_simp
      nlinarith only [t,bn',mul_le_mul_of_nonneg_right bn pn.le]
    refine ⟨n,fun i hi j hj => ?_⟩
    have d := dist_triangle (z i) (z n) (z j)
    rw [dist_comm (z n) (z j)] at d
    linarith only [q,d,h.gap hn hi,h.gap hn hj]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨x,hx,?_,?_⟩
  · have hl : 61/1000 ≤ ‖x‖ := by
      apply ge_of_tendsto hx.norm
      filter_upwards [eventually_ge_atTop 61] with i hi
      exact (le_add_of_nonneg_right (reserve_pos hi (h.posB i hi))).trans
        (h.control hi).2.2.2.1
    linarith
  · intro n hn
    apply le_of_tendsto (hx.dist (tendsto_const_nhds (x := z n)))
    filter_upwards [eventually_ge_atTop n] with i hi
    exact h.gap hn hi

end ClosedSimilarity.SlowStress.Inner.Bounds
#print axioms ClosedSimilarity.SlowStress.Inner.Bounds.first_mode

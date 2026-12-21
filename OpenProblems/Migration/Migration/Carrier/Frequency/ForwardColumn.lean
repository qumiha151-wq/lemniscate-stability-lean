import Migration.Carrier.Frequency.ShellSums

/-! # Uniform weighted absolute column bound for a normalized eigenvector -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {m n : ℤ}
variable {K u : ℤ → ℝ} {k : ℕ} {C : ℝ}

def factor (K : ℤ → ℝ) (k : ℕ) := 2^k * 6^2 * cost K (k+2)

theorem Rapid.factor_pos (d : Rapid K) (k : ℕ) : 0 < factor K k := by
  unfold factor
  have j := d.cost_pos (k+2)
  positivity

theorem Envelope.column_entry (a : Envelope K ξ μ u) (d : Rapid K) (h : |ξ| ≤ 1)
    (k : ℕ) (n : ℤ) :
    wt n ^ k * u n ≤ factor K k * eig μ ^ k * tail (center μ) n := by
  let g := gap ξ μ n
  have p : 0 < g := gap_pos ..
  have z := eig_pos μ
  have y := a.nn n
  have w := (wt_eig h μ n).1
  have l : shell n (center μ) ≤ 6*g := (shell_le h μ n).trans
    (mul_le_mul_of_nonneg_right (by norm_num) p.le)
  have b := shell_pos n (center μ)
  have j : g^(k+2)*u n ≤ cost K (k+2) := a.all_orders d _ n
  rw [tail,← div_eq_mul_one_div,le_div_iff₀ (sq_pos_of_pos b)]
  calc
    _ ≤ (2*g*eig μ)^k*u n*(6*g)^2 := by
      have := wt_pos n
      gcongr
    _ = 2^k * 6^2 * (g^(k+2)*u n) * eig μ ^ k := by
      rw [pow_add,mul_pow,mul_pow]
      ring
    _ ≤ _ := by unfold factor; gcongr

theorem Envelope.column (a : Envelope K ξ μ u) (d : Rapid K) (h : |ξ| ≤ 1) (k : ℕ) :
    Summable (fun n => wt n ^ k * u n) ∧
      (∑' n, wt n ^ k * u n) ≤ factor K k * budget * eig μ ^ k := by
  obtain ⟨s,b⟩ := tail_total (center μ)
  have v := s.mul_left (factor K k * eig μ ^ k)
  have l := a.column_entry d h k
  have w := v.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (wt_pos n).le k) (a.nn n)) l
  refine ⟨w,(w.tsum_le_tsum l v).trans ?_⟩
  rw [tsum_mul_left,mul_right_comm (factor K k) budget]
  exact mul_le_mul_of_nonneg_left b (mul_nonneg (d.factor_pos _).le (pow_nonneg (eig_pos μ).le _))

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Envelope.column_entry
#print axioms MigrationGeometry.Carrier.Frequency.Envelope.column

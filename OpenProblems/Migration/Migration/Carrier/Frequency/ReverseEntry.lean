import Migration.Carrier.Frequency.ForwardColumn

/-! # Pay for an arbitrary spectral weight before summing the squared normalization -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {m n : ℤ}
variable {K u : ℤ → ℝ} {k : ℕ} {C : ℝ}

theorem Envelope.pair_cost (a : Envelope K ξ μ u) (d : Rapid K) (k : ℕ) (m n : ℤ) :
    (max (gap ξ μ n) (gap ξ μ m))^k * u m * (u n)^2 ≤
      cost K k * ((u m)^2 + (u n)^2) := by
  have y := d.cost_pos k
  rcases le_total (gap ξ μ n) (gap ξ μ m) with l | l
  · rw [max_eq_right l]
    exact (mul_le_mul_of_nonneg_right (a.all_orders d k m) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) y.le)
  rw [max_eq_left l,show gap ξ μ n ^ k * u m * u n ^ 2 =
    (gap ξ μ n ^ k * u n)*(u m * u n) by ring]
  apply (mul_le_mul_of_nonneg_right (a.all_orders d k n) (mul_nonneg (a.nn _) (a.nn _))).trans
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u m-u n),sq_nonneg (u m+u n)]) y.le

theorem Envelope.reverse_entry (a : Envelope K ξ μ u) (d : Rapid K) (h : |ξ| ≤ 1)
    (k : ℕ) (m n : ℤ) :
    eig μ ^ k * u m * (u n)^2 ≤
      factor K k * wt m ^ k * ((u m)^2+(u n)^2) * tail m n := by
  let g := max (gap ξ μ n) (gap ξ μ m)
  have p : 0 < g := (gap_pos ξ μ n).trans_le (le_max_left ..)
  have w : eig μ ≤ 2*g*wt m :=
    (wt_eig h μ m).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)) (wt_pos _).le)
  have b := shell_pos n m
  have l : shell n m ≤ 6*g := shell_pair h μ n m
  have y := a.nn m
  have z := eig_pos μ
  have j := wt_pos m
  rw [tail,← div_eq_mul_one_div,le_div_iff₀ (sq_pos_of_pos b)]
  calc
    _ ≤ (2*g*wt m)^k*u m*(u n)^2*(6*g)^2 := by gcongr
    _ = 2^k * 6^2 * wt m ^ k * (g^(k+2)*u m*(u n)^2) := by
      rw [pow_add,mul_pow,mul_pow]
      ring
    _ ≤ 2^k * 6^2 * wt m ^ k * (cost K (k+2) * ((u m)^2+(u n)^2)) :=
      mul_le_mul_of_nonneg_left (a.pair_cost d (k+2) m n) (by positivity)
    _ = _ := by unfold factor; ring

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Envelope.pair_cost
#print axioms MigrationGeometry.Carrier.Frequency.Envelope.reverse_entry

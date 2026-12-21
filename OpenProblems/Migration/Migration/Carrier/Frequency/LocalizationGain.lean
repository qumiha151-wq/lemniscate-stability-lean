import Migration.Carrier.Frequency.ConvolutionMajorant

/-! # An order-two remainder below a quartic symbol yields two powers at every iteration -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {m n : ℤ}
variable {K u : ℤ → ℝ} {k : ℕ} {C : ℝ}

structure Envelope (K : ℤ → ℝ) (ξ μ : ℝ) (u : ℤ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ u n
  bound : ∀ n, u n ≤ 1
  residual : ∀ n, |freq ξ n ^ 4 - μ| * u n ≤ (1+freq ξ n)^2 * smear K u n

theorem Envelope.gain (a : Envelope K ξ μ u) (d : Rapid K)
    (h : Localized ξ μ u k C) :
    Localized ξ μ u (k+2) ((6+8*mom K k)*C) := by
  intro n
  let w := (1+freq ξ n)^2
  let y := gap ξ μ n
  let j := |freq ξ n ^ 4 - μ|
  have w₀ : 0 < w := sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (freq_nn ξ n))
  have b : y^2*w ≤ 6*w+8*j := gap_step ξ μ n
  have p := mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg (gap_pos ξ μ n).le k) (a.nn n))
  have v := mul_le_mul_of_nonneg_left (a.residual n) (pow_nonneg (gap_pos ξ μ n).le k)
  have t := d.transfer a.nn h n
  apply (mul_le_mul_iff_right₀ w₀).mp
  change w*(y^(k+2)*u n) ≤ _
  rw [pow_add]
  calc
    _ = y^2*w * (y^k*u n) := by ring
    _ ≤ (6*w+8*j)*(y^k*u n) := p
    _ = 6*w*(y^k*u n)+8*(y^k*(j*u n)) := by ring
    _ ≤ 6*w*C+8*(y^k*(w*smear K u n)) :=
      add_le_add (mul_le_mul_of_nonneg_left (h n) (by positivity))
        (mul_le_mul_of_nonneg_left v (by norm_num))
    _ = 6*w*C+8*w*(y^k*smear K u n) := by ring
    _ ≤ 6*w*C+8*w*(mom K k*C) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by positivity))
    _ = _ := by ring

def cost (K : ℤ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (6+8*mom K k)*cost K k

theorem Rapid.cost_pos (d : Rapid K) (k : ℕ) : 0 < cost K k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    rw [cost]
    have y := d.mom_nn k
    positivity

theorem Envelope.all_orders (a : Envelope K ξ μ u) (d : Rapid K) (k : ℕ) :
    Localized ξ μ u k (cost K k) := by
  induction k with
  | zero =>
    intro n
    simpa [cost] using a.bound n
  | succ k ih =>
    intro n
    rw [cost]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (gap_one ξ μ n) (Nat.le_succ (k+1))) (a.nn n)).trans
      (a.gain d ih n)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Envelope.gain
#print axioms MigrationGeometry.Carrier.Frequency.Rapid.cost_pos
#print axioms MigrationGeometry.Carrier.Frequency.Envelope.all_orders

import Migration.Carrier.Frequency.FrequencyWeights

/-! # Transport a radial localization bound through an absolute convolution -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {m n : ℤ}
variable {K u : ℤ → ℝ} {k : ℕ} {C : ℝ}

def mom (K : ℤ → ℝ) (k : ℕ) := ∑' l, wt l ^ k * K l

structure Rapid (K : ℤ → ℝ) : Prop where
  nn : ∀ l, 0 ≤ K l
  summable : ∀ k : ℕ, Summable (fun l => wt l ^ k * K l)

def smear (K u : ℤ → ℝ) (n : ℤ) := ∑' l, K l * u (n-l)

def Localized (ξ μ : ℝ) (u : ℤ → ℝ) (k : ℕ) (C : ℝ) :=
  ∀ n, gap ξ μ n ^ k * u n ≤ C

theorem Rapid.mom_nn (d : Rapid K) (k : ℕ) : 0 ≤ mom K k :=
  tsum_nonneg fun n => mul_nonneg (pow_nonneg (wt_pos n).le k) (d.nn n)

theorem Rapid.transfer (d : Rapid K) (h : ∀ n, 0 ≤ u n)
    (v : Localized ξ μ u k C) (n : ℤ) :
    gap ξ μ n ^ k * smear K u n ≤ mom K k * C := by
  have b (l : ℤ) : gap ξ μ n ^ k * (K l * u (n-l)) ≤ wt l ^ k * K l * C := by
    have p : gap ξ μ n ≤ wt l * gap ξ μ (n-l) := by
      simpa only [sub_sub_cancel] using gap_shift ξ μ (n-l) n
    have q := pow_le_pow_left₀ (gap_pos ξ μ n).le p k
    rw [mul_pow] at q
    calc
      _ ≤ wt l ^ k * gap ξ μ (n-l)^k * (K l * u (n-l)) :=
        mul_le_mul_of_nonneg_right q (mul_nonneg (d.nn _) (h _))
      _ = wt l ^ k * K l * (gap ξ μ (n-l)^k * u (n-l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (v _) (mul_nonneg (pow_nonneg (wt_pos _).le _) (d.nn _))
  have y := (d.summable k).mul_right C
  have a := y.of_nonneg_of_le (fun l =>
    mul_nonneg (pow_nonneg (gap_pos ξ μ n).le _) (mul_nonneg (d.nn l) (h _))) b
  rw [smear,mom,← tsum_mul_left,← tsum_mul_right]
  exact a.tsum_le_tsum b y

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Rapid.mom_nn
#print axioms MigrationGeometry.Carrier.Frequency.Rapid.transfer

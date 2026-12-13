import Migration.ScalarFinal

noncomputable section
open Finset
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def powerSum (c : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), c j*y^j

/-- Chebyshev functions of the first kind on the unit interval [-1,1]. -/
def chebVal (i : ℕ) (y : ℝ) : ℝ := Real.cos ((i:ℝ) * Real.arccos y)

def chebIndex (j k : ℕ) : ℕ := ((j:ℤ)-2*k).natAbs

/-- Group all signed binomial frequencies of the same absolute value.
Cancellation takes place before any coefficient is bounded. -/
def chebCoeff (c : ℕ → ℝ) (n i : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), ∑ k ∈ range (j+1),
    if chebIndex j k = i then c j * (j.choose k:ℝ) / 2^j else 0

def chebTail (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, |chebCoeff c n (i+1)|

def chebNorm (c : ℕ → ℝ) (n : ℕ) : ℝ := |chebCoeff c n 0| + chebTail c n

def chebUpper (c : ℕ → ℝ) (n : ℕ) : ℝ := chebCoeff c n 0 + chebTail c n

theorem chebIndex_le {j k : ℕ} (hk : k ≤ j) : chebIndex j k ≤ j := by
  unfold chebIndex
  omega

private theorem cheb_cos (j k : ℕ) (y : ℝ) :
    chebVal (chebIndex j k) y = Real.cos (((j:ℝ)-2*k)*Real.arccos y) := by
  rw [chebVal,chebIndex,Nat.cast_natAbs,Int.cast_abs]
  push_cast
  rw [← Real.cos_abs (((j:ℝ)-2*k)*Real.arccos y),abs_mul,
    abs_of_nonneg (Real.arccos_nonneg y)]

private theorem cheb_term {j k : ℕ} (hk : k ≤ j) (y : ℝ) :
    (Complex.exp ((↑(-Real.arccos y):ℂ)*Complex.I)^k *
      Complex.exp ((↑(Real.arccos y):ℂ)*Complex.I)^(j-k)).re = chebVal (chebIndex j k) y := by
  rw [cheb_cos,← Complex.exp_ofReal_mul_I_re,← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul,← Complex.exp_add]
  congr 2
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem monomial_cheb (a : ℝ) (j : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    a * y^j = ∑ k ∈ range (j+1), a * (j.choose k:ℝ) / 2^j * chebVal (chebIndex j k) y := by
  have turn : Complex.exp ((↑(-Real.arccos y):ℂ)*Complex.I) +
      Complex.exp ((↑(Real.arccos y):ℂ)*Complex.I) = ((2*y:ℝ):ℂ) := by
    rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,
      Real.cos_arccos (abs_le.mp hy).1 (abs_le.mp hy).2]
    push_cast
    ring
  have eq : 2^j*y^j =
      ∑ k ∈ range (j+1), chebVal (chebIndex j k) y * (j.choose k:ℝ) := by
    rw [← mul_pow,← Complex.ofReal_re ((2*y)^j),Complex.ofReal_pow,← turn,add_pow,
      Complex.re_sum]
    apply sum_congr rfl
    intro k hk
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,
      cheb_term (Nat.le_of_lt_succ (mem_range.mp hk))]
  calc
    _ = (a / 2^j) * (2^j*y^j) := by field_simp
    _ = _ := by
      rw [eq,mul_sum]
      apply sum_congr rfl
      intro k _
      ring

theorem powerSum_cheb (c : ℕ → ℝ) (n : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    powerSum c n y = ∑ i ∈ range (n+1), chebCoeff c n i * chebVal i y := by
  unfold powerSum chebCoeff
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [monomial_cheb (c j) j hy,sum_comm (s:=range (n+1)) (t:=range (j+1))]
  apply sum_congr rfl
  intro k hk
  have hi : chebIndex j k ∈ range (n+1) :=
    mem_range.mpr ((chebIndex_le (Nat.le_of_lt_succ (mem_range.mp hk))).trans_lt (mem_range.mp hj))
  simp [ite_mul,hi]

theorem powerSum_bound (c : ℕ → ℝ) (n : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    |powerSum c n y| ≤ chebNorm c n ∧ powerSum c n y ≤ chebUpper c n := by
  let z := ∑ i ∈ range n, chebCoeff c n (i+1) * chebVal (i+1) y
  have tail : |z| ≤ chebTail c n := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have eq : powerSum c n y = chebCoeff c n 0 + z := by
    rw [powerSum_cheb c n hy,sum_range_succ',show chebVal 0 y = 1 by simp [chebVal],mul_one,
      add_comm]
  rw [eq]
  exact ⟨(abs_add_le ..).trans (add_le_add_right tail _),
    add_le_add_right ((le_abs_self z).trans tail) _⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.chebIndex_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.monomial_cheb
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.powerSum_cheb
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.powerSum_bound

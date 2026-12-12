import Migration.EnergyDigit

/-! One exact coefficient of a sum of signed monomials. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
set_option maxHeartbeats 900000
variable {ι : Type*}

def center (s : Finset ι) (d : ι→ℕ) (v : ι→ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ s, if d i=k then v i else 0

def high (s : Finset ι) (d : ι→ℕ) (v : ι→ℤ) (k w : ℕ) : ℤ :=
  ∑ i ∈ s, if k<d i then v i*(2^w)^(d i-(k+1)) else 0

theorem center_cast (s : Finset ι) (d : ι→ℕ) (v : ι→ℤ) (k : ℕ) :
    (center s d v k:ℝ) = ∑ i ∈ s, if d i=k then (v i:ℝ) else 0 := by
  simp [center]

theorem center_small (s : Finset ι) (d : ι→ℕ) (v : ι→ℤ) (k : ℕ) :
    (center s d v k:ℝ) ≤ ∑ i ∈ s, |(v i:ℝ)| := by
  rw [center_cast]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_abs_self _
  · exact abs_nonneg _

theorem remainder (s : Finset ι) (d : ι→ℕ) (v : ι→ℤ) (k w : ℕ) :
    (∑ i ∈ s, (v i:ℝ)*(2^w)^(d i)) -
      ((center s d v k:ℝ)+high s d v k w * 2^w)*(2^w)^k =
    ∑ i ∈ s, if d i<k then (v i:ℝ)*(2^w)^(d i) else 0 := by
  rw [center_cast,high,Int.cast_sum,Finset.sum_mul,←Finset.sum_add_distrib,
    Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (d i) k with a|a|a
  · simp [a,a.ne,not_lt.mpr a.le]
  · simp [a]
  · have e : (2^w:ℝ)^(d i) = (2^w:ℝ)^(d i-(k+1))*(2^w:ℝ)*(2^w:ℝ)^k := by
      rw [←pow_succ,←pow_add]
      congr 1
      omega
    simp only [if_pos a,if_neg a.ne',if_neg (not_lt.mpr a.le),Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,zero_add,e]
    ring

theorem low_abs (s : Finset ι) (d : ι→ℕ) (v : ι→ℤ) (k w : ℕ) :
    |∑ i ∈ s, if d i<k then (v i:ℝ)*(2^w)^(d i) else 0| * (2:ℝ)^w ≤
    (∑ i ∈ s, |(v i:ℝ)|)*(2^w)^k := by
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : d i < k
  · rw [if_pos e,abs_mul,abs_of_nonneg (show 0≤((2:ℝ)^w)^(d i) by positivity),
      mul_assoc,←pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (one_le_pow₀ (by norm_num)) (Nat.succ_le_of_lt e)) (abs_nonneg _)
  · rw [if_neg e,abs_zero,zero_mul]
    positivity

theorem read_sum (s : Finset ι) (d : ι→ℕ) (v : ι→ℤ) (k w : ℕ) (r : ℤ)
    (hr : (r:ℝ)= ∑ i ∈ s, (v i:ℝ)*(2^w)^(d i))
    (hc : (0:ℝ) ≤ center s d v k)
    (cap : 2*(∑ i ∈ s, |(v i:ℝ)|)<2^w) :
    read w k r=center s d v k := by
  apply read_real (y:=high s d v k w) hc
  · linarith only [center_small s d v k,cap,hc]
  rw [hr,remainder]
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ)≤2^w by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (low_abs s d v k w) (by norm_num : (0:ℝ)≤2)).trans_lt ?_
  rw [←mul_assoc,mul_comm (_^k)]
  exact mul_lt_mul_of_pos_right cap (by positivity)

end MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.read_sum

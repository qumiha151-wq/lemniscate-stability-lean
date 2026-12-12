import LengthGrowth.ActualFlow.RadiusPacking

/-! Three interchangeable placements of the unweighted entry of a cubic tensor.
The two arguments of the flattened matrix then have squared norms W and W R². -/
noncomputable section
open Finset
namespace LengthGrowth.BernoulliCubic

def share (a b c : ℝ) : ℝ := 3 * (a*b) / (a*b + b*c + c*a)

theorem cycle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    share a b c + share b c a + share c a b = 3 := by
  unfold share
  rw [show b*c+c*a+a*b=a*b+b*c+c*a by ring,
      show c*a+a*b+b*c=a*b+b*c+c*a by ring, ← add_div, ← add_div]
  exact (div_eq_iff (by positivity : a*b+b*c+c*a≠0)).2 (by ring)

variable {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (C : ι → ι → ι → ℝ)

private theorem rot (A : ι → ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A j k i) =
     ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem redistribute (pos : ∀ i, 0 < w i)
    (sym : ∀ i j k, C i j k = C j k i) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, C i j k * x i * x j * x k) =
     ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
       share (w i) (w j) (w k) * C i j k * x i * x j * x k := by
  let A (i j k : ι) := share (w i) (w j) (w k) * C i j k * x i * x j * x k
  have eq : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      (A i j k + A j k i + A k i j)) =
      3 * ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, C i j k * x i * x j * x k := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    dsimp only [A]
    rw [← sym j k i, ← sym i j k]
    linear_combination (C i j k * x i * x j * x k) * cycle (pos i) (pos j) (pos k)
  simp only [sum_add_distrib] at eq
  have a := rot s A
  have b := rot s (fun i j k => A j k i)
  change _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A i j k
  linarith only [eq,a,b]

theorem pair_norm :
    (∑ j ∈ s, ∑ k ∈ s, w j * (x j * x k)^2) =
     (∑ j ∈ s, w j * (x j)^2) * ∑ k ∈ s, (x k)^2 := by
  rw [sum_mul]
  simp only [mul_sum, mul_pow, mul_assoc]

/-- A pair of disjoint column blocks can be combined in quadrature. -/
theorem column_blocks {p q R W z : ℝ}
    (hR : 0 ≤ R) (hW : 0 ≤ W) (pieces : p^2+q^2 ≤ (R*W)^2)
    (cost : |z| ≤ 2.051*p + 0.398*q) : |z| ≤ 2.09 * R * W := by
  have sq : (2.051*p+0.398*q)^2 ≤ (2.09*R*W)^2 := by
    nlinarith only [sq_nonneg (0.398*p-2.051*q), sq_nonneg p, sq_nonneg q, pieces]
  exact cost.trans (le_of_sq_le_sq sq (by positivity))

/-- From a bound on the Laurent shifts to an operator bound for the omitted columns. -/
theorem omitted_column_constant {T : ℝ} (bound : T ≤ 27) :
    (60/13:ℝ) * T * Real.sqrt ((8/3)/(64:ℝ)^3) ≤ 0.398 := by
  have h : Real.sqrt ((8/3)/(64:ℝ)^3) ≤ 0.00319 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have nn := Real.sqrt_nonneg ((8/3)/(64:ℝ)^3)
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr bound) nn]

end LengthGrowth.BernoulliCubic
#print axioms LengthGrowth.BernoulliCubic.redistribute
#print axioms LengthGrowth.BernoulliCubic.column_blocks

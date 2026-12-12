import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cauchy-Schwarz on a frequency band and summability of the resulting
inverse square-root bounds over dyadic scales. -/

namespace LengthGrowth.RotatingFront.Rows.Join

theorem mode_root {ι : Type*} (I : Finset ι) (ξ c : ι → ℝ) (r : ℕ) {N C : ℝ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hi : (I.card : ℝ) ≤ N)
    (hx : ∀ i ∈ I, N ≤ ξ i ∧ ξ i ≤ 2*N)
    (h : ∑ i ∈ I, (c i)^2 ≤ C^2/(N^(r+2))^2) :
    ∑ i ∈ I, |ξ i ^ (r+1) * c i| ≤ 2^(r+1)*C/Real.sqrt N := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hb : ∑ i ∈ I, (ξ i ^ (r+1))^2 ≤ N * ((2*N)^(r+1))^2 := by
    calc
      _ ≤ ∑ _i ∈ I, ((2*N)^(r+1))^2 := by
        apply Finset.sum_le_sum
        intro i hi'
        have hp := pow_le_pow_left₀ (hn.le.trans (hx i hi').1) (hx i hi').2 (r+1)
        exact pow_le_pow_left₀ (pow_nonneg (hn.le.trans (hx i hi').1) _) hp 2
      _ = (I.card : ℝ) * ((2*N)^(r+1))^2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => |ξ i^(r+1)|) (fun i => |c i|)
  simp only [sq_abs,← abs_mul] at hs
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).mp
  refine hs.trans ((mul_le_mul hb h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [div_pow,Real.sq_sqrt hn.le,mul_pow,show r+2 = r+1+1 by rfl,pow_succ N (r+1)]
  field_simp

theorem mode_root_summable (r : ℕ) (C : ℝ) :
    Summable (fun n : ℕ => 2^(r+1)*C/Real.sqrt ((2:ℝ)^n)) := by
  have h : Summable (fun n : ℕ => (Real.sqrt 2)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)
  apply (h.mul_left (2^(r+1)*C)).congr
  intro n
  have he : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n),← pow_mul,
      Nat.mul_comm n 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [he,inv_pow,div_eq_mul_inv]

#print axioms mode_root
#print axioms mode_root_summable

end LengthGrowth.RotatingFront.Rows.Join

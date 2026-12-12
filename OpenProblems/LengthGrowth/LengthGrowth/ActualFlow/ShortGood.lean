import LengthGrowth.ActualFlow.ShortScaled
import Mathlib.Algebra.Polynomial.Derivative

/-! Bounds for the nominal and variational polynomial inputs and their
physical arclength derivatives. Coefficients are integer numerators. -/

open Polynomial Finset
noncomputable section
namespace LengthGrowth.RotatingFront.Short.Packed
open Middle

theorem mass_of_coeff (P : ℤ[X]) {n : ℕ} (hd : P.natDegree ≤ n)
    {a : ℤ} (ha : 0 ≤ a) (hc : ∀ j, j ≤ n → |P.coeff j| ≤ a) :
    mass P ≤ ((n+1 : ℕ) : ℤ) * a := by
  have hsub : P.support ⊆ range (n+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hd))
  calc
    _ ≤ ∑ j ∈ P.support, a := sum_le_sum fun j hj =>
      hc j ((le_natDegree_of_mem_supp j hj).trans hd)
    _ ≤ ∑ _j ∈ range (n+1), a := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ha)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem mass_derivative (P : ℤ[X]) {n : ℕ} (hd : P.natDegree ≤ n) :
    mass (derivative P) ≤ mass P * (n : ℤ) := by
  have h : ∑ j ∈ P.support, monomial j (P.coeff j) = P := by
    simpa only [sum_def] using sum_monomial_eq P
  calc
    _ = mass (∑ j ∈ P.support, monomial (j-1) (P.coeff j * (j:ℤ))) := by
      conv_lhs => rw [← h]
      simp only [derivative_sum, derivative_monomial]
    _ ≤ ∑ j ∈ P.support, mass (monomial (j-1) (P.coeff j * (j:ℤ))) := mass_sum _ _
    _ ≤ _ := by
      rw [mass, Finset.sum_mul]
      apply sum_le_sum
      intro j hj
      rw [mass_monomial, abs_mul, abs_of_nonneg (Int.natCast_nonneg j)]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (le_natDegree_of_mem_supp j hj).trans hd) (abs_nonneg _)

theorem Good.of_coeff {v : Fin 5 → ℤ[X]} (hd : ∀ i, (v i).natDegree ≤ 56)
    (hc : ∀ i j, j ≤ 56 → |(v i).coeff j| ≤ 4 * 2^128) : Good 136 v := by
  intro i
  exact ⟨hd i, (mass_of_coeff _ (hd i) (by positivity : (0:ℤ) ≤ 4 * 2^128) (hc i)).trans
    (by norm_num)⟩

theorem Good.deriv {v : Fin 5 → ℤ[X]} (h : Good 136 v) {m : ℤ} (hm : |m| ≤ 4) :
    Good 144 (fun i => C m * derivative (v i)) := by
  intro i
  obtain ⟨hd,hc⟩ := h i
  constructor
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hd)
  · calc
      _ ≤ mass (C m) * mass (derivative (v i)) := mass_mul _ _
      _ ≤ 4 * (2^136 * ((56:ℕ):ℤ)) := by
        rw [mass_C]
        exact mul_le_mul hm
          ((mass_derivative _ hd).trans (mul_le_mul_of_nonneg_right hc (by norm_num)))
          (mass_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.Good.of_coeff
#print axioms LengthGrowth.RotatingFront.Short.Packed.Good.deriv

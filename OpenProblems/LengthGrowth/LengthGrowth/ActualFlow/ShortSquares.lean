import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Cauchy estimates from integer coefficient squares. Indexing the tested
polynomials by a subfamily retains the smaller factor in front of a bound
for the full collection. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Short
open Polynomial Set

variable {ι : Type*} {n N : ℕ} {x : ℝ}

theorem eval_sq (P : ℤ[X]) (hP : P.natDegree ≤ N) (hx : x ∈ Icc 0 1) :
    |P.eval₂ (Int.castRingHom ℝ) x|^2 ≤
      ((N:ℝ)+1) * ∑ j ∈ Finset.range (N+1), (P.coeff j : ℝ)^2 := by
  have h : (∑ j ∈ Finset.range (N+1), (x^j)^2) ≤ (N:ℝ)+1 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (N+1), (1:ℝ) := by
        apply Finset.sum_le_sum
        exact fun j _ => pow_le_one₀ (pow_nonneg hx.1 j) (pow_le_one₀ hx.1 hx.2)
      _ = _ := by simp
  rw [sq_abs,Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP)]
  apply (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N+1))
    (fun j => (P.coeff j:ℝ)) (fun j => x^j)).trans
  rw [mul_comm ((N:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cauchy_on (s : Finset ι) (P : ι → ℤ[X]) (hP : ∀ i ∈ s, (P i).natDegree ≤ N)
    (hx : x ∈ Icc 0 1) :
    (∑ i ∈ s, |(P i).eval₂ (Int.castRingHom ℝ) x|)^2 ≤
      (s.card:ℝ)*((N:ℝ)+1) *
        ∑ i ∈ s, ∑ j ∈ Finset.range (N+1), ((P i).coeff j : ℝ)^2 := by
  let f (i : ι) := |(P i).eval₂ (Int.castRingHom ℝ) x|
  have h : (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (f i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => eval_sq (P i) (hP i hi) hx

theorem cauchy (P : Fin n → ℤ[X]) (hP : ∀ i, (P i).natDegree ≤ N)
    (hx : x ∈ Icc 0 1) :
    (∑ i, |(P i).eval₂ (Int.castRingHom ℝ) x|)^2 ≤
      (n:ℝ)*((N:ℝ)+1) *
        ∑ i, ∑ j ∈ Finset.range (N+1), ((P i).coeff j : ℝ)^2 := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    cauchy_on Finset.univ P (fun i _ => hP i) hx

/-- Only the selected rows need the degree bound. The total integer sum
may contain additional rows, such as the other components of a defect. -/
theorem bound_from_squares (s t : Finset ι) (st : s ⊆ t) (P : ι → ℤ[X])
    (hP : ∀ i ∈ s, (P i).natDegree ≤ N) {B : ℤ} (hb : 0 ≤ B)
    (cap : (s.card:ℤ)*((N:ℤ)+1) *
      (∑ i ∈ t, ∑ j ∈ Finset.range (N+1), ((P i).coeff j)^2) ≤ B^2)
    (hx : x ∈ Icc 0 1) :
    (∑ i ∈ s, |(P i).eval₂ (Int.castRingHom ℝ) x|) ≤ (B:ℝ) := by
  have big : (s.card:ℝ)*((N:ℝ)+1) *
      (∑ i ∈ t, ∑ j ∈ Finset.range (N+1), ((P i).coeff j:ℝ)^2) ≤ (B:ℝ)^2 := by
    exact_mod_cast cap
  have small : (∑ i ∈ s, |(P i).eval₂ (Int.castRingHom ℝ) x|)^2 ≤ (B:ℝ)^2 := by
    refine (cauchy_on s P hP hx).trans (le_trans ?_ big)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg st
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  exact le_of_sq_le_sq small (by exact_mod_cast hb)

/-- A single state component uses the common four-component energy. -/
theorem component_168 (t : Finset ι) (P : ι → ℤ[X]) {i : ι} (hi : i ∈ t)
    (hP : (P i).natDegree ≤ 168) {B : ℤ} (hb : 0 ≤ B)
    (cap : 169 * (∑ k ∈ t, ∑ j ∈ Finset.range (168+1), ((P k).coeff j)^2) ≤ B^2)
    (hx : x ∈ Icc 0 1) :
    |(P i).eval₂ (Int.castRingHom ℝ) x| ≤ (B:ℝ) := by
  have e := bound_from_squares (N:=168) {i} t (Finset.singleton_subset_iff.mpr hi) P
    (by simpa using hP) hb (by simpa using cap) hx
  simpa using e

/-- Two entries in a response row use the common eight-entry energy. -/
theorem pair_168 (t : Finset ι) (P : ι → ℤ[X]) {i j : ι} (hi : i ∈ t) (hj : j ∈ t)
    (ne : i ≠ j) (h₁ : (P i).natDegree ≤ 168) (h₂ : (P j).natDegree ≤ 168)
    {B : ℤ} (hb : 0 ≤ B)
    (cap : 338 * (∑ k ∈ t, ∑ m ∈ Finset.range (168+1), ((P k).coeff m)^2) ≤ B^2)
    (hx : x ∈ Icc 0 1) :
    |(P i).eval₂ (Int.castRingHom ℝ) x| + |(P j).eval₂ (Int.castRingHom ℝ) x| ≤ (B:ℝ) := by
  classical
  have sub : ({i,j} : Finset ι) ⊆ t := by simp [Finset.insert_subset_iff,hi,hj]
  have e := bound_from_squares (N:=168) {i,j} t sub P
    (by simp [h₁,h₂]) hb (by simpa [ne] using cap) hx
  simpa [ne] using e

#print axioms component_168
#print axioms pair_168
#print axioms cauchy
#print axioms bound_from_squares

end LengthGrowth.RotatingFront.Short

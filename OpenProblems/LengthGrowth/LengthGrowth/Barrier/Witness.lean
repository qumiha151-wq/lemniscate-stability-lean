import LengthGrowth.ActualFlow.ShortMiddle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Testing a symmetric Laurent polynomial by one integer square. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Polynomial Finset
open LengthGrowth.RotatingFront.Short.Middle

def atC (z : ℂ) (P : ℤ[X]) : ℂ := P.eval₂ (Int.castRingHom ℂ) z

/-- Three evaluations encode a real trigonometric polynomial at one
point. The reciprocal evaluation removes the need for a second word. -/
def Mark (B : ℤ) (z : ℂ) (n : ℕ) (m u : ℤ) (v : ℝ) : Prop :=
  ∃ P : ℤ[X], P.natDegree ≤ 2*n ∧ mass P ≤ m ∧ P.eval B = u ∧
    atC (B:ℂ)⁻¹ P * (B:ℂ)^(2*n) = u ∧ atC z P = z^n * v

theorem read_back {B : ℤ} (hB : 2 ≤ B) {P : ℤ[X]} {n : ℕ} (hp : P.natDegree ≤ n) :
    (↑((reflect n P).eval B) : ℂ) = atC (B:ℂ)⁻¹ P * (B:ℂ)^n := by
  have hb : (B : ℂ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  rw [eval_reflect P hp,atC,eval₂_eq_sum,sum_def,Finset.sum_mul,Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have a : i ≤ n := (le_natDegree_of_mem_supp i hi).trans hp
  simp only [Int.cast_mul,Int.cast_pow,Int.coe_castRingHom,inv_pow]
  rw [pow_sub₀ _ hb a]
  ring

lemma mass_plus (P Q : ℤ[X]) : mass (P+Q) ≤ mass P + mass Q := by
  refine le_trans ?_ (add_le_add (mass_support P (P+Q).support)
    (mass_support Q (P+Q).support))
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le ..

lemma mass_minus (P Q : ℤ[X]) : mass (P-Q) ≤ mass P + mass Q := by
  refine le_trans ?_ (add_le_add (mass_support P (P-Q).support)
    (mass_support Q (P-Q).support))
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_sub]; exact abs_sub ..

namespace Mark
variable {B : ℤ} {z : ℂ} {n k : ℕ} {m u r w : ℤ} {v y : ℝ}

theorem nonneg (h : Mark B z n m u v) : 0 ≤ m := by
  obtain ⟨P,_,a,_⟩ := h
  exact (mass_nonneg P).trans a

theorem enlarge (h : Mark B z n m u v) (hr : m ≤ r) : Mark B z n r u v := by
  obtain ⟨P,hp,a,c,d,e⟩ := h
  exact ⟨P,hp,a.trans hr,c,d,e⟩

theorem const (B : ℤ) (z : ℂ) (n : ℕ) (a : ℤ) :
    Mark B z n |a| (a*B^n) a := by
  by_cases hB : B = 0
  · subst B
    refine ⟨monomial n a,(natDegree_monomial_le _).trans (by omega),
      (mass_monomial n a).le,eval_monomial,?_,?_⟩
    · cases n <;> simp [atC,eval₂_monomial]
    · simp [atC,eval₂_monomial,mul_comm]
  have hb : (B:ℂ) ≠ 0 := by exact_mod_cast hB
  refine ⟨monomial n a,(natDegree_monomial_le _).trans (by omega),
    (mass_monomial n a).le,eval_monomial,?_,?_⟩
  · simp only [atC,eval₂_monomial,Int.coe_castRingHom,Int.cast_mul,
      Int.cast_pow,two_mul,pow_add,inv_pow]
    field_simp
  · simp [atC,eval₂_monomial,mul_comm]

theorem add (h : Mark B z n m u v) (b : Mark B z n r w y) :
    Mark B z n (m+r) (u+w) (v+y) := by
  obtain ⟨P,p,a,c,d,e⟩ := h
  obtain ⟨Q,q,f,g,i,j⟩ := b
  refine ⟨P+Q,(natDegree_add_le _ _).trans (max_le p q),(mass_plus _ _).trans
    (add_le_add a f),by rw [eval_add,c,g],?_,?_⟩
  · simp only [atC,eval₂_add,add_mul,Int.cast_add] at *
    rw [d,i]
  · simp only [atC,eval₂_add,Complex.ofReal_add,mul_add] at *
    rw [e,j]

theorem sub (h : Mark B z n m u v) (b : Mark B z n r w y) :
    Mark B z n (m+r) (u-w) (v-y) := by
  obtain ⟨P,p,a,c,d,e⟩ := h
  obtain ⟨Q,q,f,g,i,j⟩ := b
  refine ⟨P-Q,(natDegree_sub_le _ _).trans (max_le p q),(mass_minus _ _).trans
    (add_le_add a f),by rw [eval_sub,c,g],?_,?_⟩
  · simp only [atC,eval₂_sub,sub_mul,Int.cast_sub] at *
    rw [d,i]
  · simp only [atC,eval₂_sub,Complex.ofReal_sub, mul_sub] at *
    rw [e,j]

theorem mul (h : Mark B z n m u v) (b : Mark B z k r w y) :
    Mark B z (n+k) (m*r) (u*w) (v*y) := by
  obtain ⟨P,p,a,c,d,e⟩ := h
  obtain ⟨Q,q,f,g,i,j⟩ := b
  refine ⟨P*Q,(natDegree_mul_le).trans (by omega),(mass_mul _ _).trans
    (mul_le_mul a f (mass_nonneg _) (le_trans (mass_nonneg _) a)),
    by rw [eval_mul,c,g],?_,?_⟩
  · simp only [atC,eval₂_mul,Int.cast_mul,mul_add,pow_add] at *
    rw [←d,←i]
    ring
  · simp only [atC,eval₂_mul,pow_add,Complex.ofReal_mul] at *
    rw [e,j]
    ring

end Mark

end

section

open Polynomial Finset
open LengthGrowth.RotatingFront.Short.Middle

/-- A single digit in the square of the evaluation. -/
def digit (B : ℤ) (n : ℕ) (u : ℤ) : ℤ := ((u*u+B^(2*n)/2)/B^(2*n)) % B

namespace Mark
variable {B : ℤ} {z : ℂ} {n : ℕ} {m u : ℤ} {v : ℝ}

theorem sumsq (hB : 2 ≤ B) (hn : 0 < n) (hm : m^2 < B/2)
    {P : ℤ[X]} (hd : P.natDegree ≤ 2*n) (hp : mass P ≤ m)
    (hu : P.eval B = u) (he : atC (B:ℂ)⁻¹ P * (B:ℂ)^(2*n) = u) :
    ∑ j ∈ range (2*n+1), (P.coeff j)^2 = digit B n u := by
  have hr : (reflect (2*n) P).eval B = u := by exact_mod_cast (read_back hB hd).trans he
  have q := squares ({0}:Finset ℕ) (fun _ => P) (n:=2*n) (by omega) hB
    (by simpa using (pow_le_pow_left₀ (mass_nonneg _) hp 2).trans_lt hm)
  simpa only [sum_singleton,hu,hr,digit] using q

theorem small (h : Mark B z n m u v) (hB : 2 ≤ B) (hn : 0 < n)
    (hm : m^2 < B/2) (hz : ‖z‖ = 1)
    {D : ℝ} (hd : 0 ≤ D) (hu : (digit B n u : ℝ) ≤ D^2) :
    |v| ≤ (2*(n:ℝ)+1)*D := by
  obtain ⟨P,l,a,c,d,e⟩ := h
  have eqn := sumsq hB hn hm l a c d
  have each (j : ℕ) (hj : j ∈ range (P.natDegree+1)) : |(P.coeff j:ℝ)| ≤ D := by
    have g : j ∈ range (2*n+1) := by
      simp only [Finset.mem_range] at hj ⊢
      omega
    have b : (P.coeff j)^2 ≤ digit B n u := by
      rw [←eqn]
      exact single_le_sum (f:=fun i => P.coeff i ^ 2) (fun _ _ => sq_nonneg _) g
    have b' : (P.coeff j:ℝ)^2 ≤ ↑(digit B n u) := by exact_mod_cast b
    exact le_of_sq_le_sq (by rw [sq_abs]; exact b'.trans hu) hd
  have e' := congrArg norm e
  simp only [norm_mul,norm_pow,hz,one_pow,Complex.norm_real,Real.norm_eq_abs,one_mul] at e'
  rw [←e',atC,eval₂_eq_sum_range]
  calc
    _ ≤ ∑ _ ∈ range (P.natDegree+1), D := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      simpa only [norm_mul,norm_pow,hz,one_pow,mul_one,Int.coe_castRingHom,
        Complex.norm_intCast] using each j hj
    _ = ((P.natDegree:ℝ)+1)*D := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right l 1) hd

theorem norm (h : Mark B z n m u v) (hz : ‖z‖ = 1) : |v| ≤ (m:ℝ) := by
  obtain ⟨P,_,a,_,_,e⟩ := h
  have e' := congrArg Norm.norm e
  simp only [norm_mul,norm_pow,hz,one_pow,Complex.norm_real,Real.norm_eq_abs,one_mul] at e'
  rw [←e',atC,eval₂_eq_sum,sum_def]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_pow,hz,one_pow,mul_one,Int.coe_castRingHom,
    Complex.norm_intCast]
  unfold mass at a
  exact_mod_cast a

theorem scalar (h : Mark B z n m u v) (a : ℤ) :
    Mark B z n (|a| *m) (a*u) (a*v) := by
  simpa only [Nat.zero_add,pow_zero,mul_one] using (Mark.const B z 0 a).mul h

theorem square (h : Mark B z n m u v) : Mark B z (2*n) (m^2) (u^2) (v^2) := by
  simpa only [sq,two_mul] using h.mul h

end Mark

end

end LengthGrowth.Barrier

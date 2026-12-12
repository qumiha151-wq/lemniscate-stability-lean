import LengthGrowth.ActualFlow.ShortMiddle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Polynomial
noncomputable section
namespace LengthGrowth.RotatingFront.Short.Packed
open Middle

/-! Homogeneous scaled residuals, with arclength differentiation supplied
in the last input. Every term has total degree three when the common
denominator is counted as an input. This accounts for the factor of
three between the input and output reflection lengths. -/

/-- The nominal residual multiplied by twice the cube of the scale. -/
def rhs {R : Type} [CommRing R] (q : R) (y dy : Fin 5 → R) : Fin 4 → R :=
  ![2 * q^2 * (y 1 - dy 0),
    2 * q^2 * (y 2 - dy 1) - y 0^3,
    2 * q * (y 0 * y 3 + q * (y 4 - dy 2)),
    q * (q^2 - 2 * y 0 * y 2 - 2 * q * dy 3)]

/-- One column of the linearized residual with the same scaling. -/
def varRhs {R : Type} [CommRing R] (q : R) (y w dw : Fin 5 → R) : Fin 4 → R :=
  ![2 * q^2 * (w 1 - dw 0),
    2 * q^2 * (w 2 - dw 1) - 3 * y 0 * y 0 * w 0,
    2 * q * (y 3 * w 0 + y 0 * w 3 + q * (w 4 - dw 2)),
    -2 * q * (y 2 * w 0 + y 0 * w 2 + q * dw 3)]

def Q : ℤ[X] := C (2^128)

def Good (e : ℕ) (v : Fin 5 → ℤ[X]) : Prop :=
  ∀ i, (v i).natDegree ≤ 56 ∧ mass (v i) ≤ 2^e

theorem eval_rhs (B : ℤ) (q : ℤ[X]) (y dy : Fin 5 → ℤ[X]) (i : Fin 4) :
    (rhs q y dy i).eval B =
    rhs (q.eval B) (fun j => (y j).eval B) (fun j => (dy j).eval B) i := by
  fin_cases i <;> simp [rhs]

theorem eval_varRhs (B : ℤ) (q : ℤ[X]) (y w dw : Fin 5 → ℤ[X]) (i : Fin 4) :
    (varRhs q y w dw i).eval B =
    varRhs (q.eval B) (fun j => (y j).eval B) (fun j => (w j).eval B)
      (fun j => (dw j).eval B) i := by
  fin_cases i <;> simp [varRhs]

theorem mass_add (p r : ℤ[X]) : mass (p+r) ≤ mass p + mass r := by
  calc
    _ ≤ ∑ i ∈ (p+r).support, (|p.coeff i| + |r.coeff i|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [coeff_add]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (mass_support _ _) (mass_support _ _)

theorem mass_neg (p : ℤ[X]) : mass (-p) = mass p := by
  simp [mass]

theorem mass_sub (p r : ℤ[X]) : mass (p-r) ≤ mass p + mass r := by
  rw [sub_eq_add_neg]
  exact (mass_add _ _).trans (by rw [mass_neg])

theorem mass_C (a : ℤ) : mass (C a) = |a| := by
  rw [← monomial_zero_left, mass_monomial]

/-- A degree bound, its simultaneous reflection, and an upper bound
for the sum of absolute values of the coefficients. -/
private structure Info (n : ℕ) (p r : ℤ[X]) (m : ℤ) : Prop where
  deg : p.natDegree ≤ n
  rev : reflect n p = r
  size : mass p ≤ m

namespace Info

variable {n k : ℕ} {p r a b : ℤ[X]} {m l : ℤ}

private theorem init (h : p.natDegree ≤ n) (hm : mass p ≤ m) :
    Info n p (reflect n p) m := ⟨h,rfl,hm⟩

private theorem add (x : Info n p r m) (y : Info n a b l) :
    Info n (p+a) (r+b) (m+l) :=
  ⟨(natDegree_add_le _ _).trans (max_le x.deg y.deg),
    by rw [reflect_add, x.rev, y.rev],
    (mass_add _ _).trans (add_le_add x.size y.size)⟩

private theorem sub (x : Info n p r m) (y : Info n a b l) :
    Info n (p-a) (r-b) (m+l) :=
  ⟨(natDegree_sub_le _ _).trans (max_le x.deg y.deg),
    by rw [reflect_sub, x.rev, y.rev],
    (mass_sub _ _).trans (add_le_add x.size y.size)⟩

private theorem neg (x : Info n p r m) : Info n (-p) (-r) m :=
  ⟨by rw [natDegree_neg]; exact x.deg, by rw [reflect_neg, x.rev],
    by rw [mass_neg]; exact x.size⟩

private theorem mul (x : Info n p r m) (y : Info k a b l) :
    Info (n+k) (p*a) (r*b) (m*l) :=
  ⟨natDegree_mul_le_of_le x.deg y.deg,
    by rw [reflect_mul _ _ x.deg y.deg, x.rev, y.rev],
    (mass_mul _ _).trans (mul_le_mul x.size y.size (mass_nonneg _)
      ((mass_nonneg _).trans x.size))⟩

private theorem square (x : Info n p r m) : Info (n+n) (p^2) (r^2) (m^2) := by
  simpa only [sq] using x.mul x

private theorem cube (x : Info n p r m) : Info (n+n+n) (p^3) (r^3) (m^3) := by
  simpa only [show (3:ℕ) = 2+1 from rfl, pow_succ] using x.square.mul x

private theorem numeral (a : ℤ) (ha : 0 ≤ a) : Info 0 (C a) (C a) a :=
  ⟨by simp, by rw [reflect_C, pow_zero, mul_one], by rw [mass_C, abs_of_nonneg ha]⟩

private theorem two : Info 0 2 2 2 := by simpa only [C_ofNat] using numeral 2 (by decide)
private theorem three : Info 0 3 3 3 := by simpa only [C_ofNat] using numeral 3 (by decide)

end Info

private def cost (q : ℤ) (y d : Fin 5 → ℤ) : Fin 4 → ℤ :=
  ![2 * q^2 * (y 1 + d 0),
    2 * q^2 * (y 2 + d 1) + y 0^3,
    2 * q * (y 0 * y 3 + q * (y 4 + d 2)),
    q * (q^2 + 2 * y 0 * y 2 + 2 * q * d 3)]

private def varCost (q : ℤ) (y w d : Fin 5 → ℤ) : Fin 4 → ℤ :=
  ![2 * q^2 * (w 1 + d 0),
    2 * q^2 * (w 2 + d 1) + 3 * y 0 * y 0 * w 0,
    2 * q * (y 3 * w 0 + y 0 * w 3 + q * (w 4 + d 2)),
    2 * q * (y 2 * w 0 + y 0 * w 2 + q * d 3)]

private theorem rhs_info {q q' : ℤ[X]} {y y' d d' : Fin 5 → ℤ[X]}
    {a : ℤ} {b c : Fin 5 → ℤ}
    (hq : Info 56 q q' a)
    (hy : ∀ j, Info 56 (y j) (y' j) (b j))
    (hd : ∀ j, Info 56 (d j) (d' j) (c j))
    (i : Fin 4) :
    Info 168 (rhs q y d i) (rhs q' y' d' i) (cost a b c i) := by
  fin_cases i
  · exact (Info.two.mul hq.square).mul ((hy 1).sub (hd 0))
  · exact ((Info.two.mul hq.square).mul ((hy 2).sub (hd 1))).sub (hy 0).cube
  · exact (Info.two.mul hq).mul (((hy 0).mul (hy 3)).add (hq.mul ((hy 4).sub (hd 2))))
  · exact hq.mul ((hq.square.sub ((Info.two.mul (hy 0)).mul (hy 2))).sub
      ((Info.two.mul hq).mul (hd 3)))

private theorem varRhs_info {q q' : ℤ[X]} {y y' w w' d d' : Fin 5 → ℤ[X]}
    {a : ℤ} {b c e : Fin 5 → ℤ}
    (hq : Info 56 q q' a)
    (hy : ∀ j, Info 56 (y j) (y' j) (b j))
    (hw : ∀ j, Info 56 (w j) (w' j) (c j))
    (hd : ∀ j, Info 56 (d j) (d' j) (e j))
    (i : Fin 4) :
    Info 168 (varRhs q y w d i) (varRhs q' y' w' d' i) (varCost a b c e i) := by
  fin_cases i
  · exact (Info.two.mul hq.square).mul ((hw 1).sub (hd 0))
  · exact ((Info.two.mul hq.square).mul ((hw 2).sub (hd 1))).sub
      (((Info.three.mul (hy 0)).mul (hy 0)).mul (hw 0))
  · exact (Info.two.mul hq).mul ((((hy 3).mul (hw 0)).add ((hy 0).mul (hw 3))).add
      (hq.mul ((hw 4).sub (hd 2))))
  · exact (Info.two.neg.mul hq).mul ((((hy 2).mul (hw 0)).add ((hy 0).mul (hw 2))).add
      (hq.mul (hd 3)))

theorem reflect_rhs (q : ℤ[X]) (y dy : Fin 5 → ℤ[X])
    (hq : q.natDegree ≤ 56) (hy : ∀ j, (y j).natDegree ≤ 56)
    (hd : ∀ j, (dy j).natDegree ≤ 56) (i : Fin 4) :
    reflect 168 (rhs q y dy i) = rhs (reflect 56 q)
      (fun j => reflect 56 (y j)) (fun j => reflect 56 (dy j)) i :=
  (rhs_info (Info.init hq (le_refl _)) (fun j => Info.init (hy j) (le_refl _))
    (fun j => Info.init (hd j) (le_refl _)) i).rev

theorem reflect_varRhs (q : ℤ[X]) (y w dw : Fin 5 → ℤ[X])
    (hq : q.natDegree ≤ 56) (hy : ∀ j, (y j).natDegree ≤ 56)
    (hw : ∀ j, (w j).natDegree ≤ 56) (hd : ∀ j, (dw j).natDegree ≤ 56)
    (i : Fin 4) :
    reflect 168 (varRhs q y w dw i) = varRhs (reflect 56 q)
      (fun j => reflect 56 (y j)) (fun j => reflect 56 (w j))
      (fun j => reflect 56 (dw j)) i :=
  (varRhs_info (Info.init hq (le_refl _)) (fun j => Info.init (hy j) (le_refl _))
    (fun j => Info.init (hw j) (le_refl _)) (fun j => Info.init (hd j) (le_refl _)) i).rev


theorem eval_reflect_rhs (B : ℤ) (q : ℤ[X]) (y dy : Fin 5 → ℤ[X])
    (hq : q.natDegree ≤ 56) (hy : ∀ j, (y j).natDegree ≤ 56)
    (hd : ∀ j, (dy j).natDegree ≤ 56) (i : Fin 4) :
    (reflect 168 (rhs q y dy i)).eval B =
      rhs ((reflect 56 q).eval B) (fun j => (reflect 56 (y j)).eval B)
        (fun j => (reflect 56 (dy j)).eval B) i := by
  rw [reflect_rhs q y dy hq hy hd i, eval_rhs]

theorem eval_reflect_varRhs (B : ℤ) (q : ℤ[X]) (y w dw : Fin 5 → ℤ[X])
    (hq : q.natDegree ≤ 56) (hy : ∀ j, (y j).natDegree ≤ 56)
    (hw : ∀ j, (w j).natDegree ≤ 56) (hd : ∀ j, (dw j).natDegree ≤ 56)
    (i : Fin 4) :
    (reflect 168 (varRhs q y w dw i)).eval B =
      varRhs ((reflect 56 q).eval B) (fun j => (reflect 56 (y j)).eval B)
        (fun j => (reflect 56 (w j)).eval B) (fun j => (reflect 56 (dw j)).eval B) i := by
  rw [reflect_varRhs q y w dw hq hy hw hd i, eval_varRhs]

theorem Q_degree : Q.natDegree ≤ 56 := by rw [Q, natDegree_C]; decide

theorem eval_Q (B : ℤ) : Q.eval B = 2^128 := by rw [Q, eval_C]

theorem eval_reflect_Q (B : ℤ) : (reflect 56 Q).eval B = 2^128 * B^56 := by
  rw [Q, reflect_C, eval_mul, eval_C, eval_pow, eval_X]

private theorem Q_info : Info 56 Q (reflect 56 Q) (2^128) :=
  Info.init Q_degree (by rw [Q, mass_C, abs_of_nonneg (by positivity)])

private theorem Good.info {e : ℕ} {v : Fin 5 → ℤ[X]} (h : Good e v) (j : Fin 5) :
    Info 56 (v j) (reflect 56 (v j)) (2^e) :=
  Info.init (h j).1 (h j).2

set_option exponentiation.threshold 512 in
private theorem cost_le (i : Fin 4) :
    cost (2^128) (fun _ => 2^136) (fun _ => 2^144) i ≤ 2^411 := by
  fin_cases i <;> norm_num [cost]

set_option exponentiation.threshold 512 in
private theorem varCost_le (i : Fin 4) :
    varCost (2^128) (fun _ => 2^136) (fun _ => 2^136) (fun _ => 2^144) i ≤ 2^411 := by
  fin_cases i <;> norm_num [varCost]

theorem rhs_bounds {y dy : Fin 5 → ℤ[X]} (hy : Good 136 y) (hd : Good 144 dy)
    (i : Fin 4) :
    (rhs Q y dy i).natDegree ≤ 168 ∧ mass (rhs Q y dy i) ≤ 2^411 := by
  have h := rhs_info Q_info hy.info hd.info i
  exact ⟨h.deg, h.size.trans (cost_le i)⟩

theorem varRhs_bounds {y w dw : Fin 5 → ℤ[X]}
    (hy : Good 136 y) (hw : Good 136 w) (hd : Good 144 dw) (i : Fin 4) :
    (varRhs Q y w dw i).natDegree ≤ 168 ∧ mass (varRhs Q y w dw i) ≤ 2^411 := by
  have h := varRhs_info Q_info hy.info hw.info hd.info i
  exact ⟨h.deg, h.size.trans (varCost_le i)⟩

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.eval_rhs
#print axioms LengthGrowth.RotatingFront.Short.Packed.eval_varRhs
#print axioms LengthGrowth.RotatingFront.Short.Packed.eval_reflect_rhs
#print axioms LengthGrowth.RotatingFront.Short.Packed.eval_reflect_varRhs
#print axioms LengthGrowth.RotatingFront.Short.Packed.rhs_bounds
#print axioms LengthGrowth.RotatingFront.Short.Packed.varRhs_bounds

import LengthGrowth.ActualFlow.ShortGood
import LengthGrowth.ActualFlow.ShortSquares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-! From two integer evaluations of each input to pointwise bounds for
four nominal defects and the two entries in each response row. The two
integer calculators require only input values in forward and reflected
order, so they can also be fed by a separate list evaluator. -/

open Polynomial Set
namespace LengthGrowth.RotatingFront.Short.Packed

def packBase : ℤ := 2^832

/-- Divide, round and retain only the middle digit in base 2^832. -/
def extractDigit (z : ℤ) : ℤ :=
  ((z + packBase^168 / 2) / packBase^168) % packBase

def dot4 (u v : Fin 4 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Integer inputs are the two forward vectors followed by their reflections. -/
def Ycalc (y dy ry rdy : Fin 5 → ℤ) : ℤ :=
  extractDigit (dot4 (rhs (2^128) y dy) (rhs (2^128 * packBase^56) ry rdy))

/-- The nominal values in both directions precede the two columns in each direction. -/
def Wcalc (y ry : Fin 5 → ℤ) (w dw rw rdw : Fin 2 → Fin 5 → ℤ) : ℤ :=
  let pair := fun j : Fin 2 =>
    dot4 (varRhs (2^128) y (w j) (dw j))
      (varRhs (2^128 * packBase^56) ry (rw j) (rdw j))
  extractDigit (pair 0 + pair 1)

noncomputable section

def pack (v : Fin 5 → ℤ[X]) (i : Fin 5) : ℤ := (v i).eval packBase
def packRev (v : Fin 5 → ℤ[X]) (i : Fin 5) : ℤ :=
  (reflect 56 (v i)).eval packBase

def Ysquare (y dy : Fin 5 → ℤ[X]) : ℤ :=
  Ycalc (pack y) (pack dy) (packRev y) (packRev dy)

def Wsquare (y : Fin 5 → ℤ[X]) (w dw : Fin 2 → Fin 5 → ℤ[X]) : ℤ :=
  Wcalc (pack y) (packRev y) (fun j => pack (w j)) (fun j => pack (dw j))
    (fun j => packRev (w j)) (fun j => packRev (dw j))

variable {y dy : Fin 5 → ℤ[X]} {w dw : Fin 2 → Fin 5 → ℤ[X]}

private theorem energy {ι : Type} [Fintype ι] (P : ι → ℤ[X])
    (hc : Fintype.card ι ≤ 8) (hm : ∀ i, Middle.mass (P i) ≤ 2^411) :
    (∑ i, ∑ j ∈ Finset.range 169, ((P i).coeff j)^2) =
      extractDigit (∑ i, (P i).eval packBase * (reflect 168 (P i)).eval packBase) :=
  Middle.eight_squares Finset.univ P (by rwa [Finset.card_univ]) (fun i _ => hm i)

theorem Ysquare_eq (hy : Good 136 y) (hd : Good 144 dy) :
    Ysquare y dy = ∑ i, ∑ j ∈ Finset.range 169, ((rhs Q y dy i).coeff j)^2 := by
  rw [energy (rhs Q y dy) (by simp) (fun i => (rhs_bounds hy hd i).2)]
  simp only [eval_rhs, eval_reflect_rhs packBase Q y dy Q_degree (fun j => (hy j).1)
    (fun j => (hd j).1), eval_Q, eval_reflect_Q, Fin.sum_univ_four]
  rfl

theorem Wsquare_eq (hy : Good 136 y) (hw : ∀ j, Good 136 (w j))
    (hd : ∀ j, Good 144 (dw j)) :
    Wsquare y w dw =
      ∑ k : Fin 2 × Fin 4, ∑ j ∈ Finset.range 169,
        ((varRhs Q y (w k.1) (dw k.1) k.2).coeff j)^2 := by
  rw [energy (fun k : Fin 2 × Fin 4 => varRhs Q y (w k.1) (dw k.1) k.2)
    (by simp) (fun k => (varRhs_bounds hy (hw k.1) (hd k.1) k.2).2)]
  have refl (k : Fin 2) := eval_reflect_varRhs packBase Q y (w k) (dw k)
    Q_degree (fun j => (hy j).1) (fun j => (hw k j).1) (fun j => (hd k j).1)
  simp only [Fintype.sum_prod_type, eval_varRhs, refl, eval_Q, eval_reflect_Q,
    Fin.sum_univ_two, Fin.sum_univ_four]
  rfl

theorem nominal_estimate (hy : Good 136 y) (hd : Good 144 dy) {B : ℤ} (hb : 0 ≤ B)
    (bound : 169 * Ysquare y dy ≤ B^2) {x : ℝ} (hx : x ∈ Icc 0 1) (i : Fin 4) :
    |(rhs Q y dy i).eval₂ (Int.castRingHom ℝ) x| ≤ (B:ℝ) := by
  rw [Ysquare_eq hy hd] at bound
  exact component_168 Finset.univ (rhs Q y dy) (Finset.mem_univ i)
    (rhs_bounds hy hd i).1 hb bound hx

theorem response_estimate (hy : Good 136 y) (hw : ∀ j, Good 136 (w j))
    (hd : ∀ j, Good 144 (dw j)) {B : ℤ} (hb : 0 ≤ B)
    (bound : 338 * Wsquare y w dw ≤ B^2) {x : ℝ} (hx : x ∈ Icc 0 1) (i : Fin 4) :
    |(varRhs Q y (w 0) (dw 0) i).eval₂ (Int.castRingHom ℝ) x| +
    |(varRhs Q y (w 1) (dw 1) i).eval₂ (Int.castRingHom ℝ) x| ≤ (B:ℝ) := by
  rw [Wsquare_eq hy hw hd] at bound
  exact pair_168 Finset.univ (fun k : Fin 2 × Fin 4 => varRhs Q y (w k.1) (dw k.1) k.2)
    (Finset.mem_univ (0,i)) (Finset.mem_univ (1,i))
    (fun h => (show (0:Fin 2) ≠ 1 by decide) (congrArg Prod.fst h))
    (varRhs_bounds hy (hw 0) (hd 0) i).1 (varRhs_bounds hy (hw 1) (hd 1) i).1
    hb bound hx

end
end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.Ysquare_eq
#print axioms LengthGrowth.RotatingFront.Short.Packed.Wsquare_eq
#print axioms LengthGrowth.RotatingFront.Short.Packed.nominal_estimate
#print axioms LengthGrowth.RotatingFront.Short.Packed.response_estimate

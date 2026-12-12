import LengthGrowth.ActualFlow.ShortSigned
import LengthGrowth.ActualFlow.ShortPolynomialRows
import LengthGrowth.ActualFlow.ShortCoefficients

namespace LengthGrowth.RotatingFront.Short.Packed

/-- Numerator of the unscaled polynomial at 1/2, with denominator
2^l.length. The empty list has value zero. -/
def halfNum : List ℤ → ℤ
  | [] => 0
  | a :: l => a*2^(l.length+1) + halfNum l

def halfTest (l : List ℤ) : Prop :=
  (2:ℤ)^128 * 2^l.length < 20*halfNum l

instance (l : List ℤ) : Decidable (halfTest l) := by
  unfold halfTest
  infer_instance

theorem half_value (l : List ℤ) :
    Signed.value (decode l) (1/2) * (2:ℝ)^l.length = (halfNum l:ℝ) := by
  induction l with
  | nil => simp [decode,halfNum,Signed.value]
  | cons a l ih =>
    rw [decode,halfNum,List.length_cons,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,←ih,pow_succ]
    simp only [Signed.value,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_X,Int.coe_castRingHom]
    ring

/-- The integer test at the midpoint of the crossing segment yields
the strict positive lower bound required by the zero-count theorem. -/
theorem half_pass {l : List ℤ} (h : halfTest l) :
    1/20 < Signed.scale (decode l) (1/2) := by
  have a : (Signed.grid:ℝ) * (2:ℝ)^l.length < 20*(halfNum l:ℝ) := by
    unfold Signed.grid
    unfold halfTest at h
    exact_mod_cast h
  rw [Signed.scale, lt_div_iff₀ Signed.grid_pos]
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^l.length)
  rw [half_value]
  linarith only [a]

end LengthGrowth.RotatingFront.Short.Packed
#print axioms LengthGrowth.RotatingFront.Short.Packed.half_pass

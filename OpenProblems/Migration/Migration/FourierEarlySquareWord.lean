import Migration.FourierEarlySquare
import Migration.FourierMatrixChecker

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
open FourierWitness FourierWitness.Radix CrossRaw

structure Coeff where
  quartic : ℕ
  gradient : ℕ
  witness : ℕ
  constant : ℕ

def Coeff.polynomial (m : Coeff) (v w h : Poly) : Poly :=
  realScale m.quartic ((v*v)*(v*v))+realScale m.gradient (w*w)+
    realScale m.witness (h*h)-C (m.constant:ℝ)

def Coeff.word (m : Coeff) (p : ℤ) (v w h : ℤ×ℤ) : ℤ×ℤ :=
  let v2:=gaussianProduct v v
  add (gaussianScale m.quartic (gaussianProduct v2 v2))
    (add (gaussianScale ((m.gradient:ℤ)*p^2) (gaussianProduct w w))
      (add (gaussianScale ((m.witness:ℤ)*p^2) (gaussianProduct h h)) (-(m.constant:ℤ)*p^4,0)))

theorem Coeff.box (m : Coeff) {T K : ℕ} {v w h : Poly}
    (gv : FrequencyGrid v T K) (gw : FrequencyGrid w T K) (gh : FrequencyGrid h T K) :
    FrequencyGrid (m.polynomial v w h) (4*(T:ℤ)) (4*(K:ℤ)) := by
  have a:=((gv.mul gv).mul (gv.mul gv)).scale (r:=m.quartic) ⟨(m.quartic:ℤ),by simp⟩
  have b:=(gw.mul gw).scale (r:=m.gradient) ⟨(m.gradient:ℤ),by simp⟩
  have c:=(gh.mul gh).scale (r:=m.witness) ⟨(m.witness:ℤ),by simp⟩
  have d:=FrequencyGrid.constant (r:=m.constant) ⟨(m.constant:ℤ),by simp⟩
  exact ((((a.add b).add c).sub d).enlarge (by omega) (by omega))

theorem Coeff.size (m : Coeff) {v w h : Poly} {V W H : ℕ}
    (hv : weight v≤V) (hw : weight w≤W) (hh : weight h≤H) :
    weight (m.polynomial v w h)≤(m.quartic:ℝ)*V^4+m.gradient*W^2+m.witness*H^2+m.constant := by
  have v2:=weight_mul_le hv hv
  have a:=weight_realScale_le (m.quartic:ℝ) (weight_mul_le v2 v2)
  have b:=weight_realScale_le (m.gradient:ℝ) (weight_mul_le hw hw)
  have c:=weight_realScale_le (m.witness:ℝ) (weight_mul_le hh hh)
  have d:=weight_real_C (m.constant:ℝ)
  rw [abs_of_nonneg (Nat.cast_nonneg m.quartic : (0:ℝ)≤m.quartic)] at a
  rw [abs_of_nonneg (Nat.cast_nonneg m.gradient : (0:ℝ)≤m.gradient)] at b
  rw [abs_of_nonneg (Nat.cast_nonneg m.witness : (0:ℝ)≤m.witness)] at c
  rw [abs_of_nonneg (Nat.cast_nonneg m.constant : (0:ℝ)≤m.constant)] at d
  exact (weight_sub_le (weight_add_le (weight_add_le a b) c) (le_of_eq d)).trans_eq (by ring)

theorem Coeff.word_eval (m : Coeff) (bits S T K : ℕ) (v w h : Poly) (V W H : ℤ×ℤ)
    (hv : toComplex V=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S v)
    (hw : toComplex W=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S w)
    (hh : toComplex H=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S h) :
    toComplex (m.word (place bits (T*S+K)) V W H)=((radix bits:ℤ):ℂ)^((4*(T*S+K):ℕ):ℤ)*
      radixEval (radix bits) (by dsimp [radix];positivity) S (m.polynomial v w h) := by
  rw [Coeff.word,shift_power]
  simp only [toComplex_pair_add,toComplex_const,toComplex_gscale,toComplex_gprod,hv,hw,hh,Coeff.polynomial,
    realScale,map_sub,map_mul,map_add,radixEval_C,Complex.ofReal_natCast,Int.cast_natCast,Int.cast_mul,
    Int.cast_neg,Int.cast_pow]
  ring

theorem Coeff.weight_from_word (m : Coeff) (bits S T K d : ℕ) (v w h : Poly) (V W H : ℤ×ℤ)
    (hb : 0<bits) (hs : 8*(K:ℤ)<S) (hd : 8*(T*S+K)<2^d)
    (gv : FrequencyGrid v T K) (gw : FrequencyGrid w T K) (gh : FrequencyGrid h T K)
    (hv : toComplex V=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S v)
    (hw : toComplex W=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S w)
    (hh : toComplex H=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S h)
    (size : weight (m.polynomial v w h)<(offset bits:ℝ)) :
    weight (m.polynomial v w h)=(matrixNorm bits d (m.word (place bits (T*S+K)) V W H):ℝ) := by
  have grid:=m.box gv gw gh
  have hi : ((8*(T*S+K):ℕ):ℤ)<(2^d:ℕ) := by exact_mod_cast hd
  apply weight_using_masks _ _ _ _ hb _ size
  refine weight_from_packed (kLo:= -(4*(K:ℤ))) hb grid.1 ?_ size _ (m.word_eval bits S T K v w h V W H hv hw hh)
  apply fits_of_box grid.2 (by omega) (by omega)
  · push_cast;nlinarith only
  · push_cast at *;nlinarith only [hi]

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Coeff.weight_from_word

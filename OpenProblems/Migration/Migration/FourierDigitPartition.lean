import Migration.FourierEarlySquareWord

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

def lowPart (b d : ℕ) (z : ℤ) : ℤ :=
  Int.ofNat ((z+(bias b (d+1):ℤ)).toNat % ((1:ℕ) <<< (b*2^d)))-(bias b d:ℤ)
def highPart (b d : ℕ) (z : ℤ) : ℤ :=
  Int.ofNat ((z+(bias b (d+1):ℤ)).toNat >>> (b*2^d))-(bias b d:ℤ)

theorem norm_partition_step (b d : ℕ) (z : ℤ) :
    norm b (d+1) z=norm b d (lowPart b d z)+norm b d (highPart b d z) := by
  simp only [norm,readNorm,lowPart,highPart,sub_add_cancel]
  rfl

def partitionMass (b leaf : ℕ) : ℕ→ℤ→ℕ
  | 0,z=>fastNorm b leaf z
  | n+1,z=>partitionMass b leaf n (lowPart b (leaf+n) z)+
    partitionMass b leaf n (highPart b (leaf+n) z)

theorem norm_partition (b leaf n : ℕ) (hb : 0<b) (z : ℤ)
    (small : norm b (leaf+n) z<offset b) : norm b (leaf+n) z=partitionMass b leaf n z := by
  induction n generalizing z with
  | zero=>exact norm_eq_fast_of_small b leaf hb z small
  | succ n ih=>
    rw [Nat.add_succ,norm_partition_step] at small ⊢
    exact congrArg₂ Nat.add (ih _ (by omega)) (ih _ (by omega))

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
open FourierWitness FourierWitness.Radix CrossRaw

theorem Coeff.weight_from_raw_word (m : Coeff) (bits S T K d : ℕ) (v w h : Poly) (V W H : ℤ×ℤ)
    (hb : 0<bits) (hs : 8*(K:ℤ)<S) (hd : 8*(T*S+K)<2^d)
    (gv : FrequencyGrid v T K) (gw : FrequencyGrid w T K) (gh : FrequencyGrid h T K)
    (hv : toComplex V=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S v)
    (hw : toComplex W=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S w)
    (hh : toComplex H=(place bits (T*S+K):ℂ)*radixEval (radix bits) (by dsimp [radix];positivity) S h)
    (size : weight (m.polynomial v w h)<(offset bits:ℝ)) :
    weight (m.polynomial v w h)=
      ((norm bits d (m.word (place bits (T*S+K)) V W H).1+norm bits d (m.word (place bits (T*S+K)) V W H).2:ℕ):ℝ) := by
  have grid:=m.box gv gw gh
  have hi : ((8*(T*S+K):ℕ):ℤ)<(2^d:ℕ) := by exact_mod_cast hd
  apply weight_from_packed (kLo:= -(4*(K:ℤ))) hb grid.1 _ size _ (m.word_eval bits S T K v w h V W H hv hw hh)
  apply fits_of_box grid.2 (by omega) (by omega)
  · push_cast;nlinarith only
  · push_cast at *;nlinarith only [hi]

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.norm_partition

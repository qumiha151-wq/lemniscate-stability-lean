import Migration.CrossRawLowCoordinateR
import Migration.CrossRawLowWordsIJoin

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open Source226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lowI_bias_matches : (lowConcrete.2+(bias 128 15:ℤ)).toNat=lowExactI15_0 := by
  change ((lowValue F (place 128 4438) (fieldPack 128 433 10 108 vSpec angle)
    (fieldPack 128 433 10 108 daSpec witnessA) (fieldPack 128 433 10 108 bSpec witnessB)
    (fieldPack 128 433 10 108 aSpec witnessA)).2 + (bias 128 15 : ℤ)).toNat=_
  rw [v_field_number,da_field_number,b_field_number,a_field_number]
  decide +kernel

private theorem norm_from_digits (b d : ℕ) (x : ℤ) (v n : ℕ)
    (hx : (x+(bias b d:ℤ)).toNat=v) (hv : readNorm b d v=n) :
    norm b d x=n := (congrArg (readNorm b d) hx).trans hv

private theorem scaled_sum (b d f : ℕ) (x y : ℤ) (v w n m total : ℕ)
    (hx : (x+(bias b d:ℤ)).toNat=v) (hy : (y+(bias b d:ℤ)).toNat=w)
    (hv : readNorm b d v=n) (hw : readNorm b d w=m) (hsum : f^2*(n+m)=total) :
    f^2*(norm b d x+norm b d y)=total :=
  (congrArg (fun a:ℕ=>f^2*a) (congrArg₂ Nat.add
    (norm_from_digits b d x v n hx hv) (norm_from_digits b d y w m hy hw))).trans hsum

theorem exact_low_integer : F^2*(norm 128 15 lowConcrete.1+norm 128 15 lowConcrete.2)=certifiedRow.norm1 :=
  scaled_sum 128 15 F lowConcrete.1 lowConcrete.2 lowExactR15_0 lowExactI15_0
    114003179602758052428144 111556928849087741935920 certifiedRow.norm1
    lowR_bias_matches lowI_bias_matches lowExactR15_0_norm lowExactI15_0_norm (by decide +kernel)

#print axioms exact_low_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

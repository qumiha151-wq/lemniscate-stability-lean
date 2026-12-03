import Migration.TopRealSource
import Migration.TopImagSource

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem norm_from_frozen (b d : ℕ) (x : ℤ) (v n : ℕ)
    (hv : (x + (bias b d : ℤ)).toNat = v) (hn : readNorm b d v = n) :
    norm b d x = n :=
  (congrArg (readNorm b d) hv).trans hn

private theorem add_frozen_norms (b d : ℕ) (x y : ℤ) (v w n m total : ℕ)
    (hx : (x + (bias b d : ℤ)).toNat = v) (hy : (y + (bias b d : ℤ)).toNat = w)
    (hv : readNorm b d v = n) (hw : readNorm b d w = m) (hsum : n+m = total) :
    norm b d x + norm b d y = total :=
  (congrArg₂ Nat.add (norm_from_frozen b d x v n hx hv)
    (norm_from_frozen b d y w m hy hw)).trans hsum

theorem exact_top_integer : norm 192 16 topConcrete.1 + norm 192 16 topConcrete.2 =
    Source226.certifiedRow.norm0 :=
  add_frozen_norms 192 16 topConcrete.1 topConcrete.2 topRealWords16_0 topImagWords16_0
    1128303045573311491321301762412736851625085740536
    992404452318859901679809078101062991563281755840 Source226.certifiedRow.norm0
    topReal_bias_words topImag_bias_words topRealWords16_0_norm topImagWords16_0_norm
    (by decide +kernel)

#print axioms exact_top_integer

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

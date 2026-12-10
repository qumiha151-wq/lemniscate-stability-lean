import Migration.FourierFastWeight
import Migration.FourierSourceSpectrum

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness CrossRaw

/-- Three polynomial weights can use one spatial stride, radix and depth,
so the nine original rounded fields are packed only once. -/
def matrixNorm (b d : ℕ) (z : ℤ×ℤ) : ℕ :=
  fastNorm b d z.1+fastNorm b d z.2

theorem CertifiedSource.weights_of_matrix_norms (s : CertifiedSource) (b S T K d : ℕ)
    (hb : 0<b) (box : ∀k,s.fieldBox T K k)
    (hs : 8*(K:ℤ)<S) (hd : 8*(T*S+K)<2^d)
    (st : topCap s.row*F^4<offset b*s.row.denominator^4)
    (sl : lowCap s.row*F^4<offset b*F^2*s.row.denominator^4)
    (sc : crossCap s.row*F^4<offset b*(40*F^2)*s.row.denominator^4)
    (nt : matrixNorm b d (s.topInput b S T K)=s.row.norm0)
    (nl : F^2*matrixNorm b d (s.lowInput b S T K)=s.row.norm1)
    (nc : 40*F^2*matrixNorm b d (s.crossInput b S T K)=s.row.normX) : ResidualWeights s := by
  have pos : 0<(S:ℤ) := by omega
  have cap : ((8*(T*S+K):ℕ):ℤ)<(2^d:ℕ) := by exact_mod_cast hd
  have small : ((4*(T*S+K):ℕ):ℤ)<(2^d:ℕ) := by exact_mod_cast (show 4*(T*S+K)<2^d by omega)
  have crossDepth : ((2*(T*S+K):ℕ):ℤ)+((T:ℤ)+T)*S+((K:ℤ)+K)<(2^d:ℕ) := by
    push_cast at small ⊢
    linarith only [small]
  have t:=s.top_size b st
  have l:=s.low_size b sl
  have c:=s.cross_size b sc
  have top:=weight_using_masks b d _ _ hb (s.top_digits b S T K d hb box pos hs cap t) t
  have low:=weight_using_masks b d _ _ hb (s.low_digits b S T K d hb box pos (by omega) small l) l
  have cross:=weight_using_masks b d _ _ hb (s.cross_digits b S T K d hb (fun k _=>box k)
    pos (by omega) crossDepth c) c
  constructor
  · change weight s.topPoly=_
    rw [top]
    exact_mod_cast nt
  · change (F:ℝ)^2*weight s.lowPoly=_
    rw [low]
    exact_mod_cast nl
  · change (40*(F:ℝ)^2)*weight s.crossPoly=_
    rw [cross]
    exact_mod_cast nc

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.weights_of_matrix_norms

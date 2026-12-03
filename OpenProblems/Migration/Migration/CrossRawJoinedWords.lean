import Migration.CrossRawWordBounds

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

structure VerifiedWords (b d : ℕ) where
  words : ℕ
  total : ℕ
  fit : words < (1:ℕ) <<< (b*2^d)
  correct : readNorm b d words = total

def VerifiedWords.join {b d : ℕ} (l r : VerifiedWords b d) : VerifiedWords b (d+1) where
  words := l.words + (r.words <<< (b*2^d))
  total := l.total + r.total
  fit := radix_blocks_fit b d _ _ l.fit r.fit
  correct := (radix_norm_join b d _ _ l.fit).trans (congrArg₂ Nat.add l.correct r.correct)

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

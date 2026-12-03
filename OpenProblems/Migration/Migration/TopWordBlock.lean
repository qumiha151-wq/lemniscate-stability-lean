import Migration.TopDigitBounds

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

structure NormBlock (b d : ℕ) where
  words : ℕ
  total : ℕ
  fit : words < (1 : ℕ) <<< (b*2^d)
  correct : readNorm b d words = total

def NormBlock.join {b d : ℕ} (l r : NormBlock b d) : NormBlock b (d+1) where
  words := l.words + (r.words <<< (b*2^d))
  total := l.total + r.total
  fit := joined_words_lt b d _ _ l.fit r.fit
  correct := (readNorm_join_shift b d _ _ l.fit).trans (congrArg₂ Nat.add l.correct r.correct)

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

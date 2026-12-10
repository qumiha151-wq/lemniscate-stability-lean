import Migration.InitialMeanSourceStats
import Migration.SupportWitness

namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

/-- Integer polynomial differences after clearing the dyadic denominators. -/
def tanPolynomial : Pair :=
  pairAdd (pairAdd (pairShift 500 (pairScale (2^115) (angularDerivative 3584 tanTable)))
    (pairNeg (pairMul (angleSymbol referenceModes) (asPair tanTable)))) (pairNeg (asPair tanRes))

def heightPolynomial : Pair :=
  pairAdd (pairAdd (angularDerivative 3584 heightTable)
    (pairMul (.scalar 0,.scalar 4) (pairAdd (asPair tanTable) (pairNeg (asPair conjTable)))))
    (pairNeg (asPair heightRes))

def squarePolynomial : Pair :=
  pairAdd (pairAdd (pairShift 3584 (pairScalar (223*2^104)))
    (pairNeg (pairScale 1000 (pairAdd (pairScale (2^52) (asPair heightTable))
      (pairShift 512 (pairMul (asPair squareTable) (asPair squareTable)))))))
    (pairNeg (asPair squareRes))

theorem summaryPair_add (w:ℕ) (p q:Pair) :
    summaryPair w (pairAdd p q)=plusPair (summaryPair w p) (summaryPair w q) := rfl
theorem summaryPair_neg (w:ℕ) (p:Pair) :
    summaryPair w (pairNeg p)=minusPair (summaryPair w p) := rfl
theorem summaryPair_mul (w:ℕ) (p q:Pair) :
    summaryPair w (pairMul p q)=timesPair (summaryPair w p) (summaryPair w q) := rfl
theorem summaryPair_shift (w n:ℕ) (p:Pair) :
    summaryPair w (pairShift n p)=shiftPair w n (summaryPair w p) := rfl
theorem summaryPair_scale (w:ℕ) (n:ℤ) (p:Pair) :
    summaryPair w (pairScale n p)=scalePair n (summaryPair w p) := rfl
theorem summaryPair_scalar (w:ℕ) (n:ℤ) :
    summaryPair w (pairScalar n)=(Stats.scalar n, Stats.scalar 0) := rfl
theorem asPair_direct (w:ℕ) (t:Table) : summaryPair w (asPair t)=directPair w t := by
  simp only [summaryPair,asPair,project_summary,directPair]
theorem angular_direct (w m:ℕ) (t:Table) :
    summaryPair w (angularDerivative m t)=directDeriv w m t := by
  simp only [summaryPair,angularDerivative,project_summary,directDeriv]

theorem vanish_of_summary (p:Pair) (s:StatsPair) (eq:summaryPair 384 p=s)
    (hr:s.1.cap<2^384) (hi:s.2.cap<2^384) (zr:s.1.val=0) (zi:s.2.val=0) :
    p.1.poly=0 ∧ p.2.poly=0 := by
  have a : summary 384 p.1=s.1 := congrArg Prod.fst eq
  have b : summary 384 p.2=s.2 := congrArg Prod.snd eq
  exact ⟨zero_of_summary _ 384 (by rw [a];exact hr) (by rw [a];exact zr),
    zero_of_summary _ 384 (by rw [b];exact hi) (by rw [b];exact zi)⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

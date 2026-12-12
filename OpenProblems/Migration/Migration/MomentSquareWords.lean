import Migration.MomentRawFacts
import Migration.InitialMeanFast

/-! Integer identities for a single static square, using the polynomial
packing theorem of the initial mean computation. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel.ExactInitial.Packed

abbrev Lane := Raw → ℤ × ℤ
def firstLane (a : Raw) : ℤ × ℤ := (pr a, pi a)
def squareLane (a : Raw) : ℤ × ℤ := (a.re,a.im)

def signedEntry (N : ℕ) (a : Raw) (z : ℤ×ℤ) : Pair :=
  pairAdd (pairShift (N+a.space) (.scalar z.1,.scalar z.2))
    (pairShift (N-a.space) (.scalar z.1,.scalar (-z.2)))

def polynomial (N : ℕ) (f : Lane) : List Raw → Pair
  | [] => pairScalar 0
  | a::l => if a.space≤N then pairAdd (signedEntry N a (f a)) (polynomial N f l)
    else polynomial N f l

def directEntry (N : ℕ) (a : Raw) (z : ℤ×ℤ) : StatsPair :=
  plusPair (shiftPair 80 (N+a.space) (.scalar z.1,.scalar z.2))
    (shiftPair 80 (N-a.space) (.scalar z.1,.scalar (-z.2)))

def direct (N : ℕ) (f : Lane) : List Raw → StatsPair
  | [] => (.scalar 0,.scalar 0)
  | a::l => if a.space≤N then plusPair (directEntry N a (f a)) (direct N f l)
    else direct N f l

theorem summary_direct (N : ℕ) (f : Lane) (l : List Raw) :
    summaryPair 80 (polynomial N f l) = direct N f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [polynomial,direct]
    split
    · rw [←ih]
      rfl
    · exact ih

def difference (p q : List Raw) : Pair :=
  let v := polynomial 500 firstLane p
  pairAdd (pairScale 2 (pairMul v v)) (pairNeg (polynomial 1000 squareLane q))

def differenceStats (p q : List Raw) : StatsPair :=
  let v := direct 500 firstLane p
  plusPair (scalePair 2 (timesPair v v)) (minusPair (direct 1000 squareLane q))

theorem shift_check (p q : List Raw) :
    summaryPair 80 (difference p q)=differenceStats p q := by
  unfold differenceStats
  rw [←summary_direct,←summary_direct]
  rfl

def packedZero (p q : List Raw) : Prop :=
  let u := differenceStats p q
  u.1.cap < 2^80 ∧ u.1.val=0 ∧ u.2.cap < 2^80 ∧ u.2.val=0

instance (p q : List Raw) : Decidable (packedZero p q) := by
  unfold packedZero
  infer_instance

theorem packed_eq {p q : List Raw} (ok : packedZero p q) :
    (difference p q).1.poly=0 ∧ (difference p q).2.poly=0 := by
  unfold packedZero at ok
  rw [←shift_check] at ok
  exact ⟨zero_of_summary _ 80 ok.1 ok.2.1,zero_of_summary _ 80 ok.2.2.1 ok.2.2.2⟩

def squareCost (q : List Raw) : ℕ := (q.map fun a => cost2 a.re a.im).sum

def squarePower (a : Raw) : ℕ :=
  (if a.space=0 then 4 else 2)*(a.re.natAbs^2+a.im.natAbs^2)

def squareTotal (q : List Raw) : ℕ := (q.map squarePower).sum

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.packed_eq

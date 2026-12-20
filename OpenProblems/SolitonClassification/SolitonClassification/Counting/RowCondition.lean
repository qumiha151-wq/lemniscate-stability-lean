import SolitonClassification.Counting.ExhaustStrip

/-! # A finite strip statement at one marked zero of one actual profile -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

variable {p : Profile} (g : p.slow.Chart)

def secondStart (d : ℝ) (N M k : ℕ) := Cycles.duration p (advance N M k)+d

def RowHit (d : ℝ) (N M k : ℕ) (x y : ℝ) :=
  x∈cell ∧ y∈strip N M k ∧
  arcPoint g (arcTime p d span) x=arcPoint g (secondStart (p:=p) d N M k) (-y)

def RowAngle (d : ℝ) (N M k : ℕ) (x y : ℝ) :=
  Transverse p (arclength g (arcTime p (arcTime p d span) x))
    (arclength g (arcTime p (secondStart (p:=p) d N M k) (-y)))

def Correct (d : ℝ) (N M k : ℕ) :=
  (k=0 → ∀ x y, RowHit g d N M k x y → -y=x+span) ∧
  (0<k → Single N (residue N M k) (RowHit g d N M k) (RowAngle g d N M k))

theorem Visit.correct {N k r : ℕ} (v : Visit N k r) :
    ∀ᶠ n in atTop, Correct (v.s.g n) (v.launch n) N (v.M n) k := by
  rcases Nat.eq_zero_or_pos k with rfl|i
  · filter_upwards [v.diagonal] with n w
    exact ⟨fun _ => w,fun y => (lt_irrefl _ y).elim⟩
  · filter_upwards [v.one i] with n w
    refine ⟨fun e => (i.ne' e).elim,fun _ => ?_⟩
    rw [v.residue_eq]
    exact w

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.correct

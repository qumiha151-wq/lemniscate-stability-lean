import Migration.Carrier.MovingFrame.MatrixReadout

/-! # Spatial product rules up to order two for the reconstructed frame -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

variable (l : a ≤ b) (f : ContinuousData a b) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ)
  (u : Term 2 2 0 M (supTimes a b) L)

include ht

theorem Term.first (u : Term 2 2 0 M (supTimes a b) L) :
    vector l 2 1 (L f) t x = act (dx M) t x (vector l 2 0 f t x)
      + act M t x (vector l 2 1 f t x) := by
  funext i
  apply (vector_x l (L f) (r:=0) (p:=2) (by decide) t x i).unique
  apply (act_x M t x (vector l 2 1 f t x) (u:=vector l 2 0 f t)
    (vector_x l f (r:=0) (p:=2) (by decide) t x) i).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => congrFun (u.physical l f (by decide) ht y) i

theorem Term.second (u : Term 2 2 0 M (supTimes a b) L) :
    vector l 2 2 (L f) t x =
      (act (dx (dx M)) t x (vector l 2 0 f t x) + act (dx M) t x (vector l 2 1 f t x))
      + (act (dx M) t x (vector l 2 1 f t x) + act M t x (vector l 2 2 f t x)) := by
  funext i
  apply (vector_x l (L f) (r:=1) (p:=2) (by decide) t x i).unique
  have j := act_x (dx M) t x (vector l 2 1 f t x) (u:=vector l 2 0 f t)
    (vector_x l f (r:=0) (p:=2) (by decide) t x) i
  have k := act_x M t x (vector l 2 2 f t x) (u:=vector l 2 1 f t)
    (vector_x l f (r:=1) (p:=2) (by decide) t x) i
  apply (j.add k).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => congrFun (u.first l f t ht y) i

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Term.first
#print axioms MigrationGeometry.Carrier.MovingFrame.Term.second

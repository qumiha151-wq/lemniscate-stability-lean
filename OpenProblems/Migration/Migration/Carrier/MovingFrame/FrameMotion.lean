import Migration.Carrier.MovingFrame.FrameSpaceIdentity

/-! # Pull the free-end equation back from the principal frame -/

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

namespace Frame
variable {F : Frame a b d} {P : System}
  {X Y K : ContinuousData a b →L[ℂ] ContinuousData a b}

theorem Diagonalizes.pull (h : F.Diagonalizes P) (l : a ≤ b)
    (u : P.Represents (supTimes a b) L)
    (r : Term 2 2 0 F.R (supTimes a b) X) (j : Term 0 0 0 F.S (supTimes a b) Y)
    (w : SpatialMap (F.law P) (supTimes a b) K)
    {v f : ContinuousData a b} (m : SolvesC K v (Y f)) :
    SolvesC L (X v) f := by
  change Motion 2 (X v) (f + L (X v))
  rw [motion_iff l]
  intro i t ht x
  have z : Motion 2 v (Y f + K v) := m
  apply (r.time l z ht x i).congr_deriv
  exact congrFun (h.physical_identity l u r j w v f (Ioo_subset_Icc_self ht) x) i

theorem Diagonalizes.lift (h : F.Diagonalizes P) (l : a ≤ b)
    (u : P.Represents (supTimes a b) L)
    (r : Term 2 2 0 F.R (supTimes a b) X) (j : Term 0 0 0 F.S (supTimes a b) Y)
    (G : Macro.Inverse (F.law P)) (f : ContinuousData a b) :
    SolvesC L ((X.comp (G.sup.comp Y)) f) f :=
  h.pull l u r j G.sup_map (G.continuous _)

end Frame

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.Diagonalizes.pull
#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.Diagonalizes.lift

import Migration.Carrier.MovingFrame.FrameIdentity

/-! # A differential identity for the transformed solution on the full closed strip -/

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

theorem spatial_identity (l : a ≤ b) (u : P.Represents (supTimes a b) L)
    (r : Term 2 2 0 F.R (supTimes a b) X)
    (v : ContinuousData a b) {t : ℝ} (s : t ∈ Icc a b) (x : ℝ) :
    vector l 0 0 (L (X v)) t x =
      F.transformed P t x (vector l 2 0 v t x) (vector l 2 1 v t x) (vector l 2 2 v t x) := by
  rw [u.physical l _ s x,r.physical l v (by decide) s x,r.first l v t s x,r.second l v t s x]
  rfl

theorem Diagonalizes.physical_identity (h : F.Diagonalizes P) (l : a ≤ b)
    (u : P.Represents (supTimes a b) L)
    (r : Term 2 2 0 F.R (supTimes a b) X) (j : Term 0 0 0 F.S (supTimes a b) Y)
    (w : SpatialMap (F.law P) (supTimes a b) K)
    (v f : ContinuousData a b) {t : ℝ} (s : t ∈ Icc a b) (x : ℝ) :
    act (dt F.R) t x (vector l 2 0 v t x) +
      act F.R t x (vector l 0 0 (Y f + K v) t x) =
        vector l 0 0 (f + L (X v)) t x := by
  rw [vector_add,vector_add,j.physical l f le_rfl s x,
    (System.diag_represents w).physical l v s x,spatial_identity l u r v s x]
  exact h.chain s x _ _ _ _

end Frame

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.spatial_identity
#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.Diagonalizes.physical_identity

import Migration.ScalarCubic

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace AngularPiece


structure Twin where
  E : Cubic
  B : Cubic

namespace Twin

def seedRow : Twin := ⟨⟨0,0,0,0⟩,⟨0,0,0,29000000000⟩⟩

def line (L : List Twin) (i : ℕ) := (L.drop i).headD seedRow

def fits (u v : Twin) : Bool :=
  u.E.lower (-1000000000) && decide (u.E.a = v.E.d ∧ u.B.a = v.B.d)

def good : List Twin → Bool
  | [] => true
  | x :: xs => x.fits (xs.headD seedRow) && good xs

theorem good_line {L : List Twin} (h : good L = true) (i : ℕ) (hi : i < L.length) :
    (line L i).E.lower (-1000000000) = true ∧
    (line L i).E.a = (line L (i+1)).E.d ∧ (line L i).B.a = (line L (i+1)).B.d := by
  induction i generalizing L with
  | zero =>
    cases L with
    | nil => simp at hi
    | cons x xs =>
      have a := (Bool.and_eq_true_iff.mp h).1
      simpa [fits,line] using a
  | succ i ih =>
    cases L with
    | nil => simp at hi
    | cons x xs =>
      have a := (Bool.and_eq_true_iff.mp h).2
      exact ih a (Nat.lt_of_succ_lt_succ hi)

end Twin

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Twin.good_line

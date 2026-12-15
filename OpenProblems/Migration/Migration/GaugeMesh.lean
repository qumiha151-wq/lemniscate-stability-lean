import Migration.CubicFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive.Book
open LabelRate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- With time counted backwards the observation is in c. Before reaching
a cell beyond n one must traverse the full cell n. -/
def linkTest (c n : Cell) : Bool :=
  decide (4*c.k ≤ 5*n.k ∧ 4*n.k ≤ 5*c.k ∧
    (250*K ≤ c.k ∨ 16^4*H*K^4 < 3000*n.d*(9*c.k)^4))

def scanLinks : List Cell → Bool
  | c::n::xs => linkTest c n && scanLinks (n::xs)
  | _ => true

theorem scanLinks_read {xs : List Cell} (b : scanLinks xs = true) (j : ℕ)
    (hj : j+1 < xs.length) :
    linkTest (xs[j]?.getD default) (xs[j+1]?.getD default) = true := by
  induction j generalizing xs with
  | zero =>
    match xs with
    | [] => simp at hj
    | [_] => simp at hj
    | c::n::xs =>
      rw [scanLinks,Bool.and_eq_true] at b
      exact b.1
  | succ j ih =>
    match xs with
    | [] => simp at hj
    | [_] => simp at hj
    | c::n::xs =>
      rw [scanLinks,Bool.and_eq_true] at b
      exact ih b.2 (by simpa using hj)

theorem windows : scanLinks mesh.reverse = true := by decide +kernel

theorem checked_link {i : ℕ} (hi : i < 453) :
    linkTest (item i) (item (i+1)) = true := by
  have b := scanLinks_read windows i (by rw [List.length_reverse,mesh_length]; omega)
  rwa [mesh_at hi.le,mesh_at (show i+1 ≤ 453 from hi),Option.getD_some,Option.getD_some] at b

end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.scanLinks_read
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.windows
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.checked_link

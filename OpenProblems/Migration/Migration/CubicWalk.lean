import Migration.CubicFields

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

def cells : List LabelTable.Row → List ℕ → List ℕ → List Cell
  | a::b::rs, m::n::ns, x::y::zs =>
    ⟨y-x,ticks a,m⟩ :: ⟨y-x,ticks b,n⟩ :: cells rs ns (y::zs)
  | _,_,_ => []

theorem cells_read (rs : List LabelTable.Row) (ns zs : List ℕ) (i : ℕ)
    (hi : i < (cells rs ns zs).length) :
    (cells rs ns zs)[i]? = some ⟨timeStep zs i,
      ticks (rs[i]?.getD ⟨0,1,0,1,0,1⟩),ns[i]?.getD 0⟩ := by
  match rs,ns,zs with
  | [],_,_ => simp [cells] at hi
  | [_],_,_ => simp [cells] at hi
  | _::_::_,[],_ => simp [cells] at hi
  | _::_::_,[_],_ => simp [cells] at hi
  | _::_::_,_::_::_,[] => simp [cells] at hi
  | _::_::_,_::_::_,[_] => simp [cells] at hi
  | a::b::rs,m::n::ns,x::y::zs =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      have e := cells_read rs ns (y::zs) i (by simp [cells] at hi; omega)
      have eq : timeStep (x::y::zs) (i+2) = timeStep (y::zs) i := by
        rw [timeStep,show (i+2)/2 = i/2+1 by omega]
        rfl
      rw [eq]
      exact e
termination_by rs.length
decreasing_by simp

def mesh := cells LabelTable.rows Panel.loadNumerators knots
theorem mesh_length : mesh.length = 454 := by decide +kernel

def item (j : ℕ) : Cell :=
  ⟨delta (453-j),ticks (sample (453-j)),Panel.loadNumerators[453-j]?.getD 0⟩

theorem mesh_at {j : ℕ} (hj : j ≤ 453) : mesh.reverse[j]? = some (item j) := by
  have a := cells_read LabelTable.rows Panel.loadNumerators knots (453-j)
    (by change 453-j < mesh.length; rw [mesh_length]; omega)
  rw [List.getElem?_reverse (by rw [mesh_length]; omega),mesh_length,
    show 454-1-j = 453-j by omega]
  exact a

def scan : List Cell → List Twin → List Ticket → Bool
  | [],[],[] => true
  | c::cs, t::ts, v::vs => valid c t.E v (readAt vs 0) && scan cs ts vs
  | _,_,_ => false

theorem scan_read {cs : List Cell} {ts : List Twin} {vs : List Ticket}
    (pass : scan cs ts vs = true) (j : ℕ) (hj : j < cs.length) :
    valid (cs[j]?.getD default) (Twin.line ts j).E (readAt vs j) (readAt vs (j+1)) = true := by
  induction j generalizing cs ts vs with
  | zero =>
    cases cs with
    | nil => simp at hj
    | cons c cs =>
      cases ts with
      | nil => simp [scan] at pass
      | cons t ts =>
        cases vs with
        | nil => simp [scan] at pass
        | cons v vs =>
          rw [scan,Bool.and_eq_true] at pass
          exact pass.1
  | succ j ih =>
    cases cs with
    | nil => simp at hj
    | cons c cs =>
      cases ts with
      | nil => simp [scan] at pass
      | cons t ts =>
        cases vs with
        | nil => simp [scan] at pass
        | cons v vs =>
          rw [scan,Bool.and_eq_true] at pass
          exact ih pass.2 (by simpa using hj)

end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.cells_read
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.mesh_length
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.mesh_at
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.scan_read

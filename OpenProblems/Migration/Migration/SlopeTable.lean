import Migration.SlopeSum

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open LabelRate LabelTable

def rowTest (d n : ℕ) (r : Row) : Bool :=
  let q := ticks r
  decide (4*4096 ≤ q ∧ q ≤ 300*4096 ∧
    4*1005*d*q^4 ≤ 1000*(2*timeScale)*4096^4 ∧
    195*5*n*10^13*(2*timeScale)*4096^4 ≤ 4*2^160*d*q^4)

/-- Consume the mesh once, two half-steps at a time. -/
def pairsOK : List Row → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | a :: b :: rs, m :: n :: ns, x :: y :: zs =>
      rowTest (y-x) m a && rowTest (y-x) n b && pairsOK rs ns (y::zs)
  | _, _, _ => false

theorem row_checks : pairsOK rows loadNumerators knots = true := by decide +kernel

theorem pairs_read {rs : List Row} {ns zs : List ℕ} (h : pairsOK rs ns zs = true)
    (i : ℕ) (hi : i < rs.length) :
    rowTest (timeStep zs i) (ns[i]?.getD 0) (rs[i]?.getD ⟨0,1,0,1,0,1⟩) = true := by
  match rs,ns,zs with
  | [],_,_ => simp at hi
  | [a],_,_ => simp [pairsOK] at h
  | a::b::rs,[],_ => simp [pairsOK] at h
  | a::b::rs,[m],_ => simp [pairsOK] at h
  | a::b::rs,m::n::ns,[] => simp [pairsOK] at h
  | a::b::rs,m::n::ns,[x] => simp [pairsOK] at h
  | a::b::rs,m::n::ns,x::y::zs =>
    rw [pairsOK,Bool.and_eq_true,Bool.and_eq_true] at h
    match i with
    | 0 => exact h.1.1
    | 1 => exact h.1.2
    | i+2 =>
      have e := pairs_read h.2 i (by simp at hi; omega)
      have eq : timeStep (x::y::zs) (i+2) = timeStep (y::zs) i := by
        rw [timeStep,show (i+2)/2 = i/2+1 by omega]
        rfl
      rw [eq]
      exact e
termination_by rs.length
decreasing_by simp

theorem checked_row (i : ℕ) (hi : i < 454) :
    rowTest (delta i) (loadNumerators[i]?.getD 0) (sample i) = true :=
  pairs_read row_checks i (by rw [count]; exact hi)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.row_checks
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.pairs_read
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.checked_row

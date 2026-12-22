import Migration.Carrier.MovingFrame.TraceChange

/-! # The same free-end inverse on both time spaces in physical coordinates -/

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

variable {P : System} {F : Frame a b d}
  {U Z X Y : ContinuousData a b →L[ℂ] ContinuousData a b}
  {H : IntegralData a b →L[ℂ] ContinuousData a b}
  {T B W : IntegralData a b →L[ℂ] IntegralData a b}

theorem Frame.Diagonalizes.free_inverse (h : F.Diagonalizes P) (l : a < b) :
    Nonempty (Solver P a b) := by
  obtain ⟨L,u⟩ := P.operator_exists (supTimes a b)
  obtain ⟨A,v⟩ := P.operator_exists (massTimes a b)
  obtain ⟨X,r⟩ := term_exists (supTimes a b) F.R (show 2+0 ≤ 2 by decide)
  obtain ⟨Z,z⟩ := term_exists (supTimes a b) F.R (show 0+0 ≤ 0 by decide)
  obtain ⟨Y,j⟩ := term_exists (supTimes a b) F.S (show 0+0 ≤ 0 by decide)
  obtain ⟨B,m⟩ := term_exists (massTimes a b) F.R (show 2+0 ≤ 2 by decide)
  obtain ⟨W,s⟩ := term_exists (massTimes a b) F.S (show 0+0 ≤ 0 by decide)
  obtain ⟨G⟩ := (F.law P).free_inverse l
  exact solve_of_match u v G.inc_map (h.lift l.le u r j G)
    (Frame.trace_match G r z j s) (Frame.weight_match G r m j s)

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.Diagonalizes.free_inverse

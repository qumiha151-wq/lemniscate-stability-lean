import Migration.Carrier.MovingFrame.DenseTrace

/-! # A common bounded inverse follows from a compatible continuous solution -/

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

structure Solver (P : System) (a b : ℝ) where
  Ac : ContinuousData a b →L[ℂ] ContinuousData a b
  Am : IntegralData a b →L[ℂ] IntegralData a b
  sup : ContinuousData a b →L[ℂ] ContinuousData a b
  mass : IntegralData a b →L[ℂ] IntegralData a b
  trace : IntegralData a b →L[ℂ] ContinuousData a b
  inc : ContinuousData a b →L[ℂ] IntegralData a b
  continuous_op : P.Represents (supTimes a b) Ac
  integral_op : P.Represents (massTimes a b) Am
  inclusion : Lifts 0 (incl a b) inc
  continuous : ∀ f, SolvesC Ac (sup f) f
  integral : ∀ f, SolvesI Am (trace f) (mass f) f
  match_trace : ∀ f i, get i (trace (inc f)) = raw 2 i (sup f)
  match_mass : ∀ f, mass (inc f) = inc (sup f)

theorem solve_of_match (u : P.Represents (supTimes a b) L)
    (v : P.Represents (massTimes a b) A) (j : Lifts 0 (incl a b) J)
    (c : ∀ f, SolvesC L (U f) f) (t : ∀ f i, get i (H (J f)) = raw 2 i (U f))
    (s : ∀ f, T (J f) = J (U f)) : Nonempty (Solver P a b) := by
  refine ⟨L,A,U,T,H,J,u,v,j,c,dense_integral j ?_,t,s⟩
  intro f
  constructor
  · intro i
    rw [s,j.raw_map,t]
  intro i
  rw [s,u.inc v j,← map_add,j.plain,t]
  exact c f i

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.solve_of_match

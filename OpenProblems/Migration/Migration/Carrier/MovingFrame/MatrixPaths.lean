import Migration.Carrier.MovingFrame.MatrixEntry

/-! # Time paths, compatible inclusions and evaluation of one term -/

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

theorem Term.paths (u : Term p q r M (supTimes a b) L) (f : ContinuousData a b) (i : Slot) :
    HasSum (fun j => block a b r M i j * raw q j f) (raw p i (L f)) :=
  u.row f i

theorem Term.inclusion (u : Term p q r M (supTimes a b) L)
    (v : Term p q r M (massTimes a b) A) (j : Lifts 0 (incl a b) J) (f : ContinuousData a b) :
    A (J f) = J (L f) := by
  apply raw_ext p
  intro i
  rw [j.raw_map]
  apply (v.row _ i).unique
  apply ((incl a b).hasSum (u.paths f i)).congr_fun
  intro n
  rw [j.raw_map]
  exact timeMul_incl _ _

theorem Term.eval (u : Term p q r M (supTimes a b) L) (f : ContinuousData a b)
    (t : Icc a b) (i : Slot) :
    HasSum (fun j => (block a b r M i j t) * raw q j f t) (raw p i (L f) t) :=
  (ContinuousMap.evalCLM ℂ t).hasSum (u.paths f i)

theorem Term.lowerOrder (u : Term p q r M (supTimes a b) L)
    {k s : ℕ} {H : ContinuousData a b →L[ℂ] ContinuousData a b}
    (v : Term k s r M (supTimes a b) H) {f g : ContinuousData a b}
    (z : ∀ i, raw q i f = raw s i g) (i : Slot) : raw p i (L f) = raw k i (H g) := by
  apply (u.paths f i).unique
  exact (v.paths g i).congr_fun fun j => by rw [z]

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Term.inclusion
#print axioms MigrationGeometry.Carrier.MovingFrame.Term.eval
#print axioms MigrationGeometry.Carrier.MovingFrame.Term.lowerOrder

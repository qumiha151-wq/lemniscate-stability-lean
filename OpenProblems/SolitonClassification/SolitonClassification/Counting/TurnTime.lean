import SolitonClassification.Sheets.BoundedOffsets

/-! # A turn in the averaged stress clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

def lapTime (t : ℝ) := 4*quarterMass t

theorem turn_positive (t : ℝ) : 0<lapTime t := by
  have := omega0_pos
  unfold lapTime quarterMass
  positivity

theorem full_turn_time (k : ℕ) (t : ℝ) :
    elapsedAt (2*(2*k)) t=k*lapTime t := by
  unfold lapTime elapsedAt
  push_cast
  ring

theorem bearing_strict {t : ℝ} (i : 0<t) : StrictMono (Reflection.bearing t) := by
  apply strictMono_of_deriv_pos
  intro H
  rw [(bearing_d i H).deriv]
  have p := omega0_pos
  have e : 0<Reflection.weight t (anomaly t H) := width_pos i H
  positivity

theorem bearing_half {t : ℝ} (i : 0<t) (u : ℝ) :
    Reflection.bearing t (u+lapTime t/2)=Reflection.bearing t u+π := by
  rw [show lapTime t/2=2*quarterMass t by unfold lapTime;ring,bearing_step i]

theorem bearing_full {t : ℝ} (i : 0<t) (u : ℝ) (k : ℕ) :
    Reflection.bearing t (u+k*lapTime t)=Reflection.bearing t u+k*(2*π) := by
  induction k with
  | zero => simp
  | succ k v =>
    rw [show u+k.succ*lapTime t=u+k*lapTime t+lapTime t/2+lapTime t/2 by push_cast;ring,
      bearing_half i,bearing_half i,v]
    push_cast
    ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.turn_positive
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.bearing_strict
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.bearing_full

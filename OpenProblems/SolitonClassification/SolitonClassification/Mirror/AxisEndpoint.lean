import SolitonClassification.Mirror.QuarterShift

/-! # The exact endpoint after an arbitrary integer number of quadrants -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def axisValue (n : ℕ) (a : ℝ) := if n%2=0 then a else 1/a
def axisMass (n : ℕ) (a : ℝ) := if n%2=0 then (1:ℝ) else a^2

def endpoint (n : ℕ) (a : ℝ) : State :=
  ((0,-D*axisValue n a),(axisMass n a,n*π/2),n*defect a)

theorem advance (n : ℕ) (a : ℝ) (z : State) (h : z=endpoint n a) :
    (z.1,(z.2.1.1,z.2.1.2+π),z.2.2+2*defect a)=endpoint (n+2) a := by
  rw [h]
  simp only [endpoint,axisValue,axisMass,Nat.add_mod_right,Nat.cast_add,Nat.cast_ofNat]
  ring_nf

theorem at_axis {a : ℝ} (i : 0<a) (n : ℕ) : orbit a (elapsedAt n a)=endpoint n a := by
  induction n using Nat.twoStepInduction with
  | zero => simp [elapsedAt,orbit_zero i,initial,endpoint,axisMass,axisValue]
  | one => simp [elapsedAt,orbit_quarter i,far,endpoint,axisMass,axisValue,div_eq_mul_inv]
  | more n ih _ =>
    rw [step_time,orbit_step i]
    exact advance n a _ ih

theorem axis_pos {a : ℝ} (h : 0<a) (n : ℕ) :
    0<axisValue n a ∧ 0<axisMass n a := by
  unfold axisValue axisMass
  split <;> constructor <;> positivity

theorem axis_ne_one {a : ℝ} (h : 0<a) (e : a≠1) (n : ℕ) : axisValue n a≠1 := by
  rw [axisValue];split
  · exact e
  intro k
  exact e ((one_mul a).symm.trans ((div_eq_iff h.ne').mp k).symm)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.at_axis
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.axis_ne_one

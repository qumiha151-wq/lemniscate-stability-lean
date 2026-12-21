import LengthGrowth.TwoEnds.OuterPanel

/-! # The classical second jet is the negative of the weighted endpoint representative -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Gauge
namespace System
variable (D : System a n R l m η C B)


variable {z : ℝ}

open Arc Grid
variable {V : Fin 5 → ℝ → ℝ}

theorem Evolution.left_second (e : D.Evolution x) (ht : 0 < t) (j : D.left.P.Sample x t V) :
    (D.data x).jet 2 t 0 = -V 2 (D.left.len t) := by
  have h := D.left.length t
  let A := D.left.len t
  let b := D.left.P.move x t
  have y := (j.tower _ D.left.front D.left.initial ht.le
    (D.left.move e.coupled.fixed.1 t)).scaled h (fun s => D.left.P.panel_jac x t s h)
  have u := (Chart.last (w := 0) (r := 0) h b (s := A) (by unfold A; linarith)).2.1
  have k : (D.left.P.panel x).J t 1 ≠ 0 := by
    rw [D.left.P.panel_jac x t 1 h,mul_one,Wing.J]
    change A * Chart.jac A b A ≠ 0
    rw [u,mul_one]
    exact (zero_lt_one.trans_le h).ne'
  have c : Continuous (D.leftIndex x t) := continuous_iff_continuousAt.mpr
    fun s => ((D.left.P.panel x).z_space (D.frame x) t s).continuousAt
  have w := panel_endpoint (v := fun s => -(D.data x).jet 2 t (D.leftIndex x t s)) y
    ((((e.fixed_interval D).row _ ht 2).comp c.continuousOn (e.left_maps D t)).neg)
    (fun _ hs => e.left_rate D ht hs) k
  change Shape.two a A b V (A*1) = -(D.data x).jet 2 t
    ((D.left.P.panel x).Z (D.frame x) t 1) at w
  rw [mul_one,(e.outer D t).2.1,Shape.two,Shape.K,
    Chart.flat_jet a h (s := A) (by unfold A; linarith) (by decide),
    Shape.z,u,inv_one,Differential.second,show V 1 A = 0 from j.first] at w
  change (D.data x).jet 2 t 0 = -V 2 A
  apply neg_injective
  rw [neg_neg,← w]
  ring

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.left_second

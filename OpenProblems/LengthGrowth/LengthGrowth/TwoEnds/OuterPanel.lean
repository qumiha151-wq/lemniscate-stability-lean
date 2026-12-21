import LengthGrowth.TwoEnds.OuterDerivative

/-! # The derivative of physical slope in the left chart has the opposite orientation -/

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

def leftIndex (x : Sources) (t : ℝ) := (D.left.P.panel x).Z (D.frame x) t

theorem Evolution.left_maps (e : D.Evolution x) (t : ℝ) :
    MapsTo (D.leftIndex x t) (Icc 0 1) (Icc 0 1) := by
  intro s hs
  let P := D.left.P.panel x
  have a : 0 ≤ P.X t s :=
    (D.left.P.panel_ends x t).1.ge.trans (((e.charts D).2.mono P t).monotone hs.1)
  have b : P.X t s ≤ (D.span x t).2 :=
    (((e.charts D).2.mono P t).monotone hs.2).trans_eq (D.left.P.panel_ends x t).2.1
  rw [← e.point_index D t (D.leftIndex x t s),leftIndex,(e.coordinates D t s).2]
  exact e.index_mem D ⟨neg_le_neg b,(neg_nonpos.mpr a).trans (e.coupled.positive t).1.le⟩

theorem Evolution.left_rate (e : D.Evolution x) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (D.left.P.unitSlope x t)
      ((D.left.P.panel x).J t z * (-(D.data x).jet 2 t (D.leftIndex x t z))) (Icc 0 1) z := by
  have a := ((e.fixed_interval D).dP _ ht (e.left_maps D t hz)).comp z
    ((D.left.P.panel x).z_space (D.frame x) t z).hasDerivWithinAt (e.left_maps D t)
  apply (a.congr (fun s hs => (e.readP D ht.le s hs.1).2.symm)
    (e.readP D ht.le z hz.1).2.symm).congr_deriv
  rw [Panel.Zu,show (D.left.P.panel x).sign = -1 by rfl,
    show (D.data x).width t = (D.frame x).width t by rfl]
  have k := (e.good D).positive t
  field_simp

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.left_rate

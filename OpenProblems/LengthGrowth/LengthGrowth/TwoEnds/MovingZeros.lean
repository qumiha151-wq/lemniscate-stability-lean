import LengthGrowth.TwoEnds.FoldedObservation

/-! # Three interior crossings on every positive-time arc and six simple zeros on every loop -/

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

theorem Evolution.three (e : D.Evolution x) (b : Accurate R a.w η C)
    (c : Clear a) (ht : 0 < t) :
    Three (D.observed x t) (D.observedP x t) (-(D.span x t).2) (D.span x t).1 ∧
      ∀ s ∈ Icc (-(D.span x t).2) (D.span x t).1, D.observed x t s = 0 →
        |s| < 48 ∧ 9/800 < |deriv (D.observed x t) s| := by
  have p : exp (-η*t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.weight.le) ht.le)
  obtain ⟨i,j⟩ := e.reach D b t
  refine c.robust D.right.front (by linarith) (by linarith) _ _ (e.observed_deriv D ht) ?_ ?_
  · exact fun _ hs => (e.observed_near D b ht.le hs).trans (by linarith)
  exact fun _ hs => (e.observedP_near D b ht hs).trans (by linarith)

theorem Evolution.six (e : D.Evolution x) (b : Accurate R a.w η C)
    (c : Clear a) (ht : 0 < t) : SixSimple ((D.data x).K t) := by
  have p := e.coupled.positive t
  have v := ((e.three D b c ht).1.arc (e.observed_deriv D ht)).reparam
    (across_arc (add_pos p.2 p.1))
  rw [← e.folded_eq D t]
  exact v.six

theorem Evolution.material_six (e : D.Evolution x) (b : Accurate R a.w η C)
    (c : Clear a) {Z : ℝ → ℝ → ℝ} (h : (D.data x).Transported n Z) (ht : 0 ≤ t) :
    SixSimple ((D.data x).mkappa Z t) :=
  (e.six D b c (loopClock_pos ht)).change
    (h.labels.derivative ht) (h.labels.pos t ht) (h.labels.shift t ht)
      (inv_ne_zero (loopScale_pos t).ne')

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.three
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.material_six

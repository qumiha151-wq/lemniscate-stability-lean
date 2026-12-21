import LengthGrowth.TwoEnds.ArmPDE

/-! # The transport coefficient is the actual coordinate speed of a solution -/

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


open Chart
namespace Wing
variable (P : Wing l a.w η C)

def place (x : Sources) (t s : ℝ) :=
  Chart.coord (lengthAt l a.w t) (P.move x t) s

def FollowsLength (x : Sources) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt (P.move x) (P.predicted x t) (Ici 0) t

theorem travel (e : P.FollowsLength x) (hl : 1 ≤ l) (hw : 0 ≤ a.w)
    (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun r => P.place x r s) (P.transport x t s) t :=
  Chart.time (hl.trans (length_min hw _ t)) (length_deriv l a.w ht)
    ((e t ht.le).hasDerivAt (Ici_mem_nhds ht)) s

theorem place_zero (x : Sources) (s : ℝ) : P.place x 0 s = s := by
  simp [place,Chart.coord,move,position_zero]

theorem place_space (x : Sources) (t s : ℝ) : HasDerivAt (P.place x t)
    (jac (lengthAt l a.w t) (P.move x t) s) s := Chart.space _ _ _

end Wing
open Gauge
namespace System
variable (D : System a n R l m η C B)

theorem Solution.moves (e : D.Solution x) :
    D.right.P.FollowsLength x ∧ D.left.P.FollowsLength x := by
  have p := D.predicted_cont e.coupled.fixed.1
  have g := D.velocity_ae e.coupled.fixed.1 e.coupled.fixed.2.2.1
  exact ⟨fun _ ht => at_start (η := η) (p := (D.U.S x).2.1)
    (g.mono fun _ j => congrArg Prod.fst j) p.fst ht,
    fun _ ht => at_start (η := η) (p := (D.U.S x).2.2)
    (g.mono fun _ j => congrArg Prod.snd j) p.snd ht⟩

theorem Solution.travel (e : D.Solution x) (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun r => D.right.P.place x r s) (D.right.P.transport x t s) t ∧
    HasDerivAt (fun r => D.left.P.place x r s) (D.left.P.transport x t s) t :=
  ⟨D.right.P.travel (e.moves D).1 D.lengths.1 D.right.speed.le ht s,
    D.left.P.travel (e.moves D).2 D.lengths.2 D.left.speed.le ht s⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.travel
#print axioms LengthGrowth.TwoEnds.Motion.System.Solution.travel

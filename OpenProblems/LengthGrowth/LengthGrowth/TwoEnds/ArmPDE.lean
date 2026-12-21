import LengthGrowth.TwoEnds.ArmLinear

/-! # Elimination of both the forcing and the artificial time weight -/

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

def Evolution (x : Sources) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ s ∂half, s < lengthAt l a.w t →
    P.timeRow x t s + Cut.motion a (lengthAt l a.w t) s =
      P.physical x t s (P.jet x t s)

def Input (x : Sources) (g : Forcing) : Prop :=
  Gauge.Value (lengthAt l a.w) g (fun t s => P.sign * exp (η*t) *
    (staticField a l t s + P.remainder x t s (P.jet x t s)))

theorem evolution (h : Matching.Front a) (hl : 1 ≤ l) (x : Sources)
    (hb : ∀ t, |P.move x t| * Join.bound ≤ 1/2) {g : Forcing}
    (e : ArmEquality a l g (P.space x)) (i : P.Input x g) :
    P.Evolution x := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  filter_upwards [P.inhomogeneous hl hw x e,i,P.jet_ae hl hw x,half_pos] with t p u k ht
  filter_upwards [p,u,k,half_pos] with s q v j hs b
  apply (P.equation h hl x ht.le (hb t) ⟨hs.le,b.le⟩ (j b).1 (j b).2 _).mp
  rw [q b,v b,← mul_assoc,P.cancel_weight,one_mul]

end Wing
open Gauge
namespace System
variable (D : System a n R l m η C B)

theorem Solution.right_equation (e : D.Solution x) :
    D.right.P.Evolution x := by
  have r : D.right.P.Input x (D.sources x).1 := by
    refine Gauge.Value.congr e.right ?_
    intro t _ s _ _
    rw [show D.right.P.sign = 1 from rfl,one_mul]
    rfl
  exact D.right.P.evolution D.front D.lengths.1 x (D.right.move e.coupled.fixed.1)
    e.curvature.right r

theorem Solution.left_equation (e : D.Solution x) :
    D.left.P.Evolution x := by
  have r : D.left.P.Input x (D.sources x).2 := by
    refine Gauge.Value.congr e.left ?_
    intro t _ s _ _
    rw [show D.left.P.sign = -1 from rfl,neg_one_mul,neg_mul]
    rfl
  exact D.left.P.evolution D.front D.lengths.2 x (D.left.move e.coupled.fixed.1)
    e.curvature.left r

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.evolution
#print axioms LengthGrowth.TwoEnds.Motion.System.Solution.right_equation
#print axioms LengthGrowth.TwoEnds.Motion.System.Solution.left_equation

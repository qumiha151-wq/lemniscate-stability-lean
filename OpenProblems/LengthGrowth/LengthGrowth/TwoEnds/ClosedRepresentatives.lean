import LengthGrowth.TwoEnds.ClosureLoop

/-! # The initial constraints are independent of exceptional sets on either arm -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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

namespace LinearSolve
variable (H₁ : LinearSolve a n R l m η C)

variable {F : Sources → Loads} {G : Sources → Speeds}

theorem Fixed.law (e : H₁.Fixed F G x) (r : RealPair (F x)) :
    Solves a l m η (F x) (H₁.S x).1 := by
  rw [e.2.1] at r ⊢
  exact H₁.solves r

theorem Fixed.speeds (e : H₁.Fixed F G x)
    (h : Matching.Front a) (p : 1 ≤ l) (q : 1 ≤ m) (k : 0 < η) :
    ∀ᵐ t ∂half, HasDerivAt (H₁.offsets x)
      (fade η t • traceSpeed (G x) t + velocities a (lengthAt l a.w t) (lengthAt m a.w t)
        (exp (-η*t) • H₁.J t x)) t := by
  rw [e.2.2.1]
  exact H₁.differential h p q k x

theorem Fixed.closure (e : H₁.Fixed F G x) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (p : u =ᵐ[endMeasure l] Closing.actual a m l (H₁.data x))
    (q : (fun s => u (-s)) =ᵐ[endMeasure m] (fun s => Closing.actual a m l (H₁.data x) (-s))) :
    Matched n m l u := by
  let v := Closing.actual a m l (H₁.data x)
  have b : back u =ᵐ[endMeasure m] back v := q.mono fun _ h => congrArg Neg.neg h
  have d := readings_ae hm b
  have i : bend (-m) u = bend (-m) v := by
    rw [bend_back,bend_back m v]
    exact congrArg Prod.fst d
  have j : Join.position (-m) u = Join.position (-m) v := by
    rw [position_back,position_back m v]
    exact congrArg Neg.neg (congrArg Prod.snd d)
  rw [exact_iff,deficit,required,i,j,readings_ae hl p]
  exact exact_iff.mp e.2.2.2

end LinearSolve
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.Fixed.law
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.Fixed.speeds
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.Fixed.closure

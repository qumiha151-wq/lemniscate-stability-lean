import LengthGrowth.TwoEnds.ForcedClosure

/-! # An exponentially small forced solution with exact nonlinear initial closure -/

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

structure Leading (U : LinearSolve a n R l m η C) (Z : Base a n l m η A) (x : Sources) : Prop where
  inputs : WithBase U Z x
  bound : ‖x‖ ≤ 2*A
  field : Solves a l m η Z.input.1.1 (U.S x).1
  matched : Matched n m l (Closing.actual a m l (U.data x))
  rate : ∀ᵐ t ∂half, HasDerivAt (U.offsets x)
    (fade η t • traceSpeed Z.input.2 t + velocities a (lengthAt l a.w t) (lengthAt m a.w t)
      (exp (-η*t) • U.J t x)) t

theorem leading (h : Matching.Front a) (k : 0 < η) (hl : 1 ≤ l) (hm : 1 ≤ m)
    {U : LinearSolve a n R l m η C} (u : Prepared U) (Z : Base a n l m η A)
    (e : A ≤ radius R/2) : ∃! x, Leading U Z x := by
  obtain ⟨x,j,r⟩ := with_base U Z h hl hm u e
  exact ⟨x,⟨j,base_size U Z h hl hm u e j,j.law U (Z.P.real_pair Z.Q),j.2.2.2,
    j.speeds U h hl hm k⟩,fun y p => r y p.inputs⟩

theorem all_leading (h : Matching.Front a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        ∃ (U : LinearSolve a n R (plusEnd n R) (minusEnd n R) η C)
          (Z : Base a n (plusEnd n R) (minusEnd n R) η (B*radius R^2)),
          Prepared U ∧ ∃! x, Leading U Z x := by
  obtain ⟨η,k,j,q⟩ := equation_seven_linear h (by norm_num : (0:ℝ) < 1/512)
  have b : η < a.w/1024 := by linarith [(lt_min_iff.mp j).2]
  obtain ⟨C,c,v⟩ := prepare h q
  obtain ⟨B,d,g⟩ := base_sources h k b.le
  refine ⟨η,C,B,k,b,c,d,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),v,g] with R p e z
  intro n i
  obtain ⟨U,u⟩ := e n i
  obtain ⟨Z⟩ := z.2 _ u.right _ u.left n u.turn
  exact ⟨U,Z,u,leading h k (by linarith [u.right.1]) (by linarith [u.left.1]) u Z z.1⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.leading
#print axioms LengthGrowth.TwoEnds.Motion.all_leading

import LengthGrowth.TwoEnds.ClosedRepresentatives

/-! # Exact nonlinear closure with arbitrary small fixed data in the two evolution equations -/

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

structure Prepared (U : LinearSolve a n R l m η C) : Prop where
  right : l ∈ Icc (R/2) (2*R)
  left : m ∈ Icc (R/2) (2*R)
  turn : l - m = n*π
  small : SmallMap R U.feedback

theorem prepare (h : Matching.Front a) (q : UniformSolve a η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
      ∃ U : LinearSolve a n R (plusEnd n R) (minusEnd n R) η C, Prepared U := by
  obtain ⟨L,C,p,c,k⟩ := q
  refine ⟨C,c,?_⟩
  filter_upwards [eventually_ge_atTop L,closure_small (η := η) h (zero_le_one.trans c)]
    with R r e
  intro n b
  obtain ⟨⟨m,f⟩,⟨l,g⟩,j⟩ := reference_ends b
  have d : plusEnd n R ∈ Icc (R/2) (2*R) := ⟨l,by linarith⟩
  have v : minusEnd n R ∈ Icc (R/2) (2*R) := ⟨m,by linarith⟩
  obtain ⟨U⟩ := k R r _ _ d v n
  exact ⟨U,d,v,j,e _ d _ v n j U⟩

theorem actual_closure (h : Matching.Front a) {σ : ℝ} (p : 0 < σ) :
    ∃ η C : ℝ, 0 < η ∧ η < min (1/8) (σ*a.w/2) ∧ 1 ≤ C ∧
    ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
      ∃ U : LinearSolve a n R (plusEnd n R) (minusEnd n R) η C,
        Prepared U ∧ ∀ f : Loads, ‖f‖ ≤ radius R/2 → ∀ b : Speeds, ‖b‖ ≤ radius R/2 →
          ∃! z : Targets, ‖z‖ ≤ radius R ∧
            Matched n (minusEnd n R) (plusEnd n R)
              (Closing.actual a (minusEnd n R) (plusEnd n R) (U.data ((f,z),b))) := by
  obtain ⟨η,r,k,v⟩ := equation_seven_linear h p
  obtain ⟨C,c,q⟩ := prepare h v
  refine ⟨η,C,r,k,c,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),q] with R i e
  intro n j
  obtain ⟨U,u⟩ := e n j
  exact ⟨U,u,fun _ g _ b => U.prescribed h (by linarith [u.right.1])
    (by linarith [u.left.1]) u.small g b⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.prepare
#print axioms LengthGrowth.TwoEnds.Motion.actual_closure

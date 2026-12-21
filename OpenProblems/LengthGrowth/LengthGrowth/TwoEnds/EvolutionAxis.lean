import LengthGrowth.TwoEnds.UnitReading

/-! # Both matching conditions hold for the actual positive-time solution for every signed turn -/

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

namespace Neumann


theorem Data.Solution.of_matching (M : Data) (h : M.Solution)
    {k : ℝ → ℝ} (c : Continuous k) (e : Matched n m l k) (w : M.width 0 = l+m)
    (v : ∀ u ∈ Icc (0:ℝ) 1, M.V 0 u = k ((l+m)*u-m)) :
    M.Aligned n := by
  have p {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) := M.read_angle c w v hz
  apply h.aligned M
  · rw [p (right_mem_Icc.mpr zero_le_one),mul_one,add_sub_cancel_right,
      LengthGrowth.TwoEnds.angle,neg_add_eq_sub]
    exact e.1
  let f := fun s => cos (LengthGrowth.TwoEnds.angle k (-bend (-m) k) s)
  calc
    M.X 0 1 = ∫ y in (0:ℝ)..1, (l+m)*f ((l+m)*y-m) := by
      rw [X,w]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le zero_le_one] at hy
      exact congrArg (fun α => (l+m)*cos α) (p hy)
    _ = 0 := by
      rw [signed_integral,mul_one,add_sub_cancel_right]
      exact left_chord c e

end Neumann

namespace System
variable (D : System a n R l m η C B)

theorem Evolution.aligned (e : D.Evolution x) : (D.data x).Aligned n :=
  (e.fixed_interval D).of_matching _ (e.joined_cont D le_rfl) e.initial
    (D.initial_frame x).1 (fun _ hz => e.initial_row D hz)

end System

theorem aligned_solution (h : Matching.Front a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        ∃ (D : System a n R (plusEnd n R) (minusEnd n R) η C B) (x : Sources),
          D.Evolution x ∧ (D.data x).Aligned n := by
  obtain ⟨η,C,B,p,j,c,b,q⟩ := reference_evolution h
  refine ⟨η,C,B,p,j,c,b,?_⟩
  filter_upwards [q] with R v
  intro n k
  obtain ⟨D,x,e⟩ := v n k
  exact ⟨D,x,e,e.aligned D⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.aligned
#print axioms LengthGrowth.TwoEnds.Motion.aligned_solution

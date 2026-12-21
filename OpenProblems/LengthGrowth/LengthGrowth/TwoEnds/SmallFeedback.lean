import LengthGrowth.TwoEnds.SmallSource

/-! # Uniform contraction bounds for the two actual nonlinear readings -/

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

variable {X : Type} [NormedAddCommGroup X] {F : Sources → X}

structure SmallMap (R : ℝ) (F : Sources → X) : Prop where
  zero : ‖F 0‖ ≤ radius R / 2
  lip : ∀ x y, ‖x‖ ≤ radius R → ‖y‖ ≤ radius R → ‖F x - F y‖ ≤ 1/2 * ‖x-y‖

theorem SmallMap.constant {z : X} (h : ‖z‖ ≤ radius R / 2) :
    SmallMap R (fun _ => z) := by
  refine ⟨h,fun x y _ _ => ?_⟩
  rw [sub_self,norm_zero]
  positivity

theorem SmallMap.pair {Y : Type} [NormedAddCommGroup Y] {G : Sources → Y}
    (h : SmallMap R F) (k : SmallMap R G) : SmallMap R (fun x => (F x,G x)) := by
  constructor
  · rw [Prod.norm_def]
    exact max_le h.zero k.zero
  intro x y p q
  rw [Prod.norm_def]
  exact max_le (h.lip x y p q) (k.lip x y p q)

theorem closure_small (h : Matching.Front a) (c : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, ∀ l ∈ Icc (R/2) (2*R), ∀ m ∈ Icc (R/2) (2*R), ∀ n : ℤ,
    l-m=n*π → ∀ (U : LinearSolve a n R l m η C), SmallMap R U.feedback := by
  filter_upwards [eventually_ge_atTop (2:ℝ),closure_bound h,absorb_base 2,
    absorb_power (16*C^2) 2 (by norm_num : (0:ℝ) < 1/2)] with R r j p q
  intro l e m f n i U
  have hl : 1 ≤ l := by linarith [e.1]
  have hm : 1 ≤ m := by linarith [f.1]
  constructor
  · rw [U.feedback_initial h hl hm]
    exact (j m f l e n i).trans ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith)) (by norm_num : (0:ℝ) ≤ 2)).trans p)
  intro x y a₁ a₂
  refine (U.feedback_difference ⟨hl,e.2⟩ ⟨hm,f.2⟩ c x y).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (add_le_add a₁ a₂) (by positivity :
    0 ≤ 8*C^2*R^2)).trans (by linarith only [q])

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.SmallMap.pair
#print axioms LengthGrowth.TwoEnds.Motion.closure_small

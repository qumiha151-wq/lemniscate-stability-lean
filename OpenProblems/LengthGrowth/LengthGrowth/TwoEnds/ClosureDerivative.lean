import LengthGrowth.TwoEnds.ReadingMatch

/-! # Differentiable signed constraints for every integer turning number and every pair of lengths -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable (p : Differential l D (truncated a l)) (q : Differential m D (truncated a m))

theorem derivative (n : ℤ) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    HasFDerivAt (constraints a n m l) (beta n p q) 0 := by
  apply quadratic_derivative _ _ (l^2 + m^2)
  intro u
  rw [taylor p q n hm hl]
  exact error_size a n hm hl u

structure Side (a : Profile) (l D : ℝ) where
  offset : ℝ
  sensor : Sensor l D offset (weight l (truncated a l))
  diff : Differential l D (truncated a l)

theorem sides (h : Matching.Front a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R, 1 ≤ R → Nonempty (Side a R D) := by
  obtain ⟨B,b,k⟩ := truncation_bound h
  have d : 0 ≤ 2+B := by linarith
  refine ⟨2+B,d,fun R hr => ?_⟩
  obtain ⟨z,s⟩ := weight_sensor hr (truncated_cont a R) (truncated_flat a hr) (k R hr)
  obtain ⟨T⟩ := differential hr d s
  exact ⟨z,s,T⟩

theorem closure_derivative (h : Matching.Front a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m l, 1 ≤ m → 1 ≤ l → ∀ n : ℤ,
      ∃ B : Data →L[ℝ] Targets, HasFDerivAt (constraints a n m l) B 0 ∧
        ‖B‖ ≤ (1+D)*(sqrt l+sqrt m) ∧
        (∀ u, B u = value l (truncated a l) u.1 - align n (value m (truncated a m) u.2)) ∧
        (∀ u, constraints a n m l u - constraints a n m l 0 - B u = error a n m l u) ∧
        ∀ u v, ‖error a n m l u - error a n m l v‖ ≤
          (l^2+m^2) * (‖u‖ + ‖v‖) * ‖u-v‖ := by
  obtain ⟨D,d,k⟩ := sides h
  refine ⟨D,d,fun m l hm hl n => ?_⟩
  obtain ⟨S⟩ := k l hl
  obtain ⟨T⟩ := k m hm
  exact ⟨beta n S.diff T.diff,derivative S.diff T.diff n hm hl,beta_norm n _ _ d,
    beta_apply n _ _,taylor S.diff T.diff n hm hl,error_lip a n hm hl⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.derivative
#print axioms LengthGrowth.TwoEnds.Closing.sides
#print axioms LengthGrowth.TwoEnds.Closing.closure_derivative

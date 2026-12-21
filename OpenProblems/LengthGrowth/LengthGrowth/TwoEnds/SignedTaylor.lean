import LengthGrowth.TwoEnds.SignedConstraints

/-! # Two-sided Taylor formula and a Lipschitz bound on the nonlinear part -/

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

theorem initial (n : ℤ) (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l)
    (p : Differential l D (truncated a l)) (q : Differential m D (truncated a m)) :
    constraints a n m l 0 = -deficit n m l (joinedCut a m l) := by
  rw [constraints,Prod.fst_zero,Prod.snd_zero,neg_zero,
    p.at_zero hl (truncated_cont a l),q.at_zero hm (truncated_cont a m),
    seed_readings h hm hl n,align_apply,readings,readings]
  ext <;> simp
  ring

theorem taylor (n : ℤ) (hm : 1 ≤ m) (hl : 1 ≤ l) (u : Data) :
    constraints a n m l u - constraints a n m l 0 - beta n p q u = error a n m l u := by
  rw [constraints,constraints,Prod.fst_zero,Prod.snd_zero,neg_zero,
    p.at_zero hl (truncated_cont a l),q.at_zero hm (truncated_cont a m),
    expand hl (truncated_cont a l),expand hm (truncated_cont a m),
    beta_apply,← q.formula (-u.2),map_neg,q.formula,map_add,map_add,map_neg,error]
  abel

theorem error_size (a : Profile) (n : ℤ) (hm : 1 ≤ m) (hl : 1 ≤ l) (u : Data) :
    ‖error a n m l u‖ ≤ (l^2 + m^2) * ‖u‖^2 := by
  rw [error,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((align_bound n _).trans ?_))
  · exact (quadratic hl (truncated_cont a l) _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le u) 2) (sq_nonneg _))
  refine (quadratic hm (truncated_cont a m) _).trans ?_
  rw [norm_neg]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le u) 2) (sq_nonneg _)

theorem error_lip (a : Profile) (n : ℤ) (hm : 1 ≤ m) (hl : 1 ≤ l) (u v : Data) :
    ‖error a n m l u - error a n m l v‖ ≤ (l^2 + m^2) * (‖u‖ + ‖v‖) * ‖u-v‖ := by
  rw [error,error,add_sub_add_comm,← map_sub,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((align_bound n _).trans ?_))
  · refine (variation hl (truncated_cont a l) _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le u) (norm_fst_le v))
      (sq_nonneg l)) (norm_fst_le (u-v)) (norm_nonneg _) (by positivity)
  refine (variation hm (truncated_cont a m) _ _).trans ?_
  rw [norm_neg,norm_neg,neg_sub_neg,norm_sub_rev]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (norm_snd_le u) (norm_snd_le v))
    (sq_nonneg m)) (norm_snd_le (u-v)) (norm_nonneg _) (by positivity)

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.initial
#print axioms LengthGrowth.TwoEnds.Closing.taylor
#print axioms LengthGrowth.TwoEnds.Closing.error_lip

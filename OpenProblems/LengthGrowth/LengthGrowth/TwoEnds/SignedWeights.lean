import LengthGrowth.TwoEnds.ClosureDerivative
import LengthGrowth.TwoEnds.NormalProjection

/-! # The two geometric normal-coordinate sensors including the negative endpoint -/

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

theorem weight_agree (hk : EqOn f g (Icc 0 R)) :
    EqOn (weight R f) (weight R g) (Icc 0 R) := by
  intro s hs
  unfold weight
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1]
  intro x hx
  have e : phase R f x = phase R g x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (hx.2.trans hs.2)]
    exact hk.mono (Icc_subset_Icc hx.1 le_rfl)
  exact congrArg sin e

theorem weight_back (m : ℝ) (k : ℝ → ℝ) (x : ℝ) :
    weight (-m) k (-x) = -weight m (back k) x := by
  have e := reverse_integral (fun r => sin (phase (-m) k r)) x
  simp only [phase_back] at e
  unfold weight
  rw [← e,neg_neg]

theorem normal_formula (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l)
    (n : ℤ) (u : Data) (α : ℝ) :
    (beta n p q u).2 =
      (∫ x in (0:ℝ)..l, normalCoord (joinedCut a m l) α l x * re u.1 x) +
      cos (n*π) * ∫ x in (0:ℝ)..m, normalCoord (joinedCut a m l) α (-m) (-x) * re u.2 x := by
  let K := joinedCut a m l
  have c := cut_continuous h hm hl
  have e : (∫ x in (0:ℝ)..l, normalCoord K α l x * re u.1 x) =
      (value l (truncated a l) u.1).2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (zero_le_one.trans hl)]
    intro x hx
    dsimp only [K]
    rw [normal_eq_weight c,weight_agree (right_cut a m l) hx]
  have j : (∫ x in (0:ℝ)..m, normalCoord K α (-m) (-x) * re u.2 x) =
      -(value m (truncated a m) u.2).2 := by
    change _ = -(∫ x in (0:ℝ)..m, weight m (truncated a m) x * re u.2 x)
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (zero_le_one.trans hm)]
    intro x hx
    dsimp only [K]
    rw [normal_eq_weight c,weight_back,weight_agree (left_cut h hm hl) hx,neg_mul]
  rw [e,j,beta_apply,Prod.snd_sub,align_apply]
  simp [sub_eq_add_neg]

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.weight_back
#print axioms LengthGrowth.TwoEnds.Closing.normal_formula

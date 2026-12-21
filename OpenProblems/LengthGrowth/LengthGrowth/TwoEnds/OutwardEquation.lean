import LengthGrowth.TwoEnds.NecessaryTraces

/-! # Reflection equivariance before and after differentiating the nonlinear equation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

def reverseK (k : ℝ → ℝ) (x : ℝ) := -k (-x)
def reverseV (v : ℝ → ℝ) (x : ℝ) := v (-x)

theorem reverse_first (k : ℝ → ℝ) : deriv (reverseK k) = reverseV (deriv k) := by
  funext s
  rw [show reverseK k = (fun r => -k (-r)) from rfl,deriv.fun_neg,deriv_comp_neg,neg_neg]
  rfl

theorem reverse_second (k : ℝ → ℝ) : deriv (reverseV k) = reverseK (deriv k) :=
  funext (deriv_comp_neg k)

theorem reverse_integral (f : ℝ → ℝ) (s : ℝ) :
    (∫ r in (0:ℝ)..s, f (-r)) = -(∫ r in (0:ℝ)..-s, f r) := by
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]

theorem reverse_G (k : ℝ → ℝ) (s : ℝ) : anchoredG (reverseK k) s = -anchoredG k (-s) := by
  have e : (fun r => deriv (reverseK k) r ^ 2 + (1 - reverseK k r ^ 4)/2) =
      fun r => deriv k (-r) ^ 2 + (1 - k (-r) ^ 4)/2 := by
    funext r
    rw [reverse_first]
    unfold reverseK reverseV
    ring
  unfold anchoredG Quarter.G
  rw [e,reverse_integral (fun r => deriv k r ^ 2 + (1 - k r ^ 4)/2),reverse_first]
  simp only [reverseK,reverseV,neg_zero]
  ring

theorem reverse_B (k : ℝ → ℝ) (s : ℝ) : anchoredB (reverseK k) s = -anchoredB k (-s) := by
  unfold anchoredB
  rw [reverse_G,reverse_first,reverse_second,reverse_first,reverse_second]
  unfold reverseK reverseV
  ring

theorem reverseV_smooth {v : ℝ → ℝ} (h : ContDiff ℝ 4 v) : ContDiff ℝ 4 (reverseV v) :=
  h.comp contDiff_neg

theorem reverse_linear (ha : Matching.Front a) {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) (s : ℝ) :
    anchoredLinear a.k v (-s) = anchoredLinear a.k (reverseV v) s := by
  have hk : ContDiff ℝ 4 a.k :=
    a.smooth.1.of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (4 : ENat))))
  have e (t : ℝ) : reverseK (fun r => a.k r + t * v r) =
      fun r => a.k r + (-t) * reverseV v r := by
    funext r
    simp only [reverseK,reverseV,(ha.parity r).1]
    ring
  have d := anchoredB_variation hk (reverseV_smooth hv) s
  have b := (d.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)).neg
  apply (anchoredB_variation hk hv (-s)).unique
  apply (b.congr_deriv (by ring)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change anchoredB _ (-s) = -anchoredB (fun r => a.k r + (-t) * reverseV v r) s
    rw [← e,reverse_B,neg_neg]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.reverse_G
#print axioms LengthGrowth.TwoEnds.reverse_B
#print axioms LengthGrowth.TwoEnds.reverse_linear

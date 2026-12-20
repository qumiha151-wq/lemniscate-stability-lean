import SolitonClassification.Ray.CyclicVariation

/-! # Uniform quadratic control of the nonlinear errors without matrix inversion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Jet

structure Local (z : Jet) (δ : ℝ) : Prop where
  shell : z.W ≤ (1/10^9)^2
  slow0 : 0 ≤ δ
  slow1 : δ ≤ 1/10^9

namespace Local

variable {z : Jet} {δ : ℝ} (l : Local z δ)

private theorem cross {X Y L : ℝ} (x : X^2 ≤ 2*L) (y : Y^2 ≤ L) (p : 0 ≤ L) :
    |X*Y| ≤ 2*L := by
  rw [abs_le]
  constructor <;> linarith only [x,y,p,sq_nonneg (X+Y),sq_nonneg (X-Y)]

include l

theorem d_small : |z.d| ≤ 1/10^9 := by
  have h : z.d^2 ≤ (1/10^9)^2 := (le_add_of_nonneg_left z.E0).trans l.shell
  exact (sq_le_sq.mp h).trans (by norm_num)

theorem linear {X : ℝ} (x : X^2 ≤ 2*z.E) :
    |X*z.e δ| ≤ z.E/10^8 ∧ |X*z.f δ| ≤ z.E/10^8 ∧ |X*z.g δ| ≤ z.E/10^8 := by
  have a := cross x z.parts.1 z.E0
  have b := cross x z.parts.2.1 z.E0
  have c := cross x z.parts.2.2 z.E0
  have u : z.a^2 ≤ 1/10^9 := by
    exact (z.parts.1.trans (z.EW.trans l.shell)).trans (by norm_num)
  have d (Y : ℝ) (v : |X*Y| ≤ 2*z.E) : |δ*(X*Y)| ≤ 2*z.E/10^9 := by
    rw [abs_mul,abs_of_nonneg l.slow0]
    linarith only [mul_le_mul l.slow1 v (abs_nonneg _) (by norm_num)]
  refine ⟨?_,?_,?_⟩
  · rw [show X*z.e δ = -(δ*(X*z.a))/3 by unfold e; ring,abs_div,abs_neg]
    rw [abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [d _ a,z.E0]
  · have j := mul_le_mul u a (abs_nonneg _) (by norm_num)
    rw [show X*z.f δ = -(z.a^2*(X*z.a))/2 - 2*(δ*(X*z.b))/3 by unfold f; ring]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_mul 2,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [d _ b,z.E0,j]
  · rw [show X*z.g δ = z.d*(X*z.a) - δ*(X*z.c) by unfold g; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [d _ c,z.E0,mul_le_mul l.d_small a (abs_nonneg _) (by norm_num)]

end Local
end Jet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.Local.linear

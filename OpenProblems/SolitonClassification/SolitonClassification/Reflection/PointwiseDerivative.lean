import SolitonClassification.Reflection.LocalRemainder

/-! # The strict Fréchet derivative of composition on a compact parameter space -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Pointwise

variable {X E F : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {U : Set E} {f : E → F} (i : IsOpen U) (h : ContDiffOn ℝ ∞ f U)
include i h

theorem derivative {z : C(X,E)} (a : z∈domain X U) :
    HasStrictFDerivAt (post f : C(X,E) → C(X,F)) (action (post (fderiv ℝ f) z)) z := by
  have c := (h.fderiv_of_isOpen i (m:=∞) (by simp)).continuousOn
  have r (x : X) : HasStrictFDerivAt f (post (fderiv ℝ f) z x) (z x) := by
    rw [post_apply c a]
    exact (h.contDiffAt (i.mem_nhds (a (mem_range_self x)))).hasStrictFDerivAt (by simp)
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε e
  have k := (domain_open i).mem_nhds a
  filter_upwards [uniform_estimate _ r e,(continuous_fst.tendsto (z,z)).eventually k,
    (continuous_snd.tendsto (z,z)).eventually k] with p b m n
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖post f p.1 x-post f p.2 x-post (fderiv ℝ f) z x (p.1 x-p.2 x)‖≤_
  rw [post_apply h.continuousOn m,post_apply h.continuousOn n]
  exact (b x (mem_univ _)).trans (mul_le_mul_of_nonneg_left
    ((p.1-p.2).norm_coe_le_norm x) e.le)

theorem derivative_value {z : C(X,E)} (a : z∈domain X U) (v : C(X,E)) (x : X) :
    fderiv ℝ (post f) z v x=fderiv ℝ f (z x) (v x) := by
  rw [(derivative i h a).hasFDerivAt.fderiv]
  change post (fderiv ℝ f) z x (v x)=_
  rw [post_apply (h.fderiv_of_isOpen i (m:=∞) (by simp)).continuousOn a]

end Pointwise

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.derivative
#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.derivative_value

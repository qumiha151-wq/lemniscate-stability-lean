import SolitonClassification.Reflection.PathEquation

/-! # At every admissible state the partial derivative is a Volterra perturbation of identity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Sampler
variable (b : Sampler V E)

open Family.Pointwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × E)} {F : P × E → V}

variable (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) {v : Input P E × Path E}
    (h : arguments v∈domain Domain U)
include i s h

theorem invertible :
    (fderiv ℝ (b.equation F) v ∘L ContinuousLinearMap.inr ℝ (Input P E) (Path E)).IsInvertible := by
  let D := post (fderiv ℝ F) (arguments v)
  let R := ContinuousLinearMap.inr ℝ (Input P E) (Path E)
  let T := ((act D).comp (arguments (P:=P) (E:=E))).comp R
  have bound (z : Path E) (p : Domain) : ‖T z p‖≤‖D‖*‖z p‖ := by
    change ‖D p (0,z p)‖≤_
    apply (D p).le_of_opNorm_le_of_le (D.norm_coe_le_norm _)
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  have k : fderiv ℝ (b.equation F) v ∘L R=1-b.integral.comp T := by
    rw [(b.equation_d i s h).fderiv]
    apply ContinuousLinearMap.ext
    intro z
    change z-b.integral (T z)-0=z-b.integral (T z)
    rw [sub_zero]
  rw [show ContinuousLinearMap.inr ℝ (Input P E) (Path E)=R from rfl,k]
  exact (b.volterra T bound).invertible (norm_nonneg _)

theorem nearby [CompleteSpace P] :
    ∀ᶠ w in 𝓝 v, RegularAt (b.equation F) w := by
  filter_upwards [((arguments (P:=P) (E:=E)).continuous.tendsto v).eventually
      ((domain_open i).mem_nhds h)] with w y
  exact ⟨b.equation_cd i s y,b.invertible i s y⟩

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.invertible
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.nearby

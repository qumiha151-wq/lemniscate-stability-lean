import SolitonClassification.Reflection.SimpleTail

/-! # Encoding endpoint equations by a single smooth map of convergent sequences -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Shooting
open Family.Pointwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (Z × ℝ)} {F : Z × ℝ → Data ℝ} {a : Z} {b : ℝ}

abbrev Base (Z : Type) := Z × Data ℝ

def pack : Base Z × Data ℝ →L[ℝ] Data (Z × ℝ) :=
  assemble.comp ((constant.comp ((ContinuousLinearMap.fst ℝ Z (Data ℝ)).comp
    (ContinuousLinearMap.fst ℝ (Base Z) (Data ℝ)))).prod
    (ContinuousLinearMap.snd ℝ (Base Z) (Data ℝ)))

theorem pack_apply (v : Base Z × Data ℝ) (n : Index) : pack v n=(v.1.1,v.2 n) := rfl

def equation (ρ : Data Index) (F : Z × ℝ → Data ℝ) (v : Base Z × Data ℝ) :=
  diagonal ρ (post F (pack v))-v.1.2

variable (ρ : Data Index) {v : Base Z × Data ℝ} (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U)
    (p : pack v∈domain Index U)
include p

theorem equation_value (c : ContinuousOn F U) (n : Index) :
    equation ρ F v n=F (v.1.1,v.2 n) (ρ n)-v.1.2 n := by
  rw [equation,ContinuousMap.sub_apply,diagonal_apply,post_apply c p];rfl

include i s

theorem smooth_near :
    ∀ᶠ u in 𝓝 v, ContDiffAt ℝ ∞ (equation ρ F) u := by
  filter_upwards [((pack (Z:=Z)).continuous.tendsto v).eventually
    ((domain_open i).mem_nhds p)] with u h
  have t := (smooth i s).contDiffAt ((domain_open i).mem_nhds h)
  exact ((diagonal (E:=ℝ) ρ).contDiff.contDiffAt.comp u (t.comp u
    (pack (Z:=Z)).contDiff.contDiffAt)).sub contDiffAt_fst.snd

theorem partial_value (y : Data ℝ) (n : Index) :
    (fderiv ℝ (equation ρ F) v ∘L ContinuousLinearMap.inr ℝ (Base Z) (Data ℝ)) y n =
      y n*slope F v.1.1 (v.2 n) (ρ n) := by
  have k := ((diagonal (E:=ℝ) ρ).hasFDerivAt.comp v
    ((derivative i s p).hasFDerivAt.comp v (pack (Z:=Z)).hasFDerivAt)).sub
      (hasFDerivAt_snd.comp v hasFDerivAt_fst)
  rw [show fderiv ℝ (equation ρ F) v=_ from k.fderiv]
  change post (fderiv ℝ F) (pack v) n (0,y n) (ρ n)-(0:ℝ)=_
  rw [post_apply (s.fderiv_of_isOpen i (m:=∞) (by simp)).continuousOn p,pack_apply,
    slope_apply,sub_zero]

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.smooth_near
#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.partial_value

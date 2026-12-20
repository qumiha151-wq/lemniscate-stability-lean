import SolitonClassification.Reflection.SubstituteFamilies

/-! # Identifying the limiting partial derivative by a scalar calculation -/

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

theorem derivative {n : Index} (s : DifferentiableAt ℝ F (a,b)) :
    HasDerivAt (fun x => F (a,x) n) (slope F a b n) b := by
  have d : HasDerivAt (fun x : ℝ => (a,x)) (0,1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  have e := s.hasFDerivAt.comp_hasDerivAt b d
  exact (ContinuousMap.evalCLM ℝ n (M:=ℝ)).hasFDerivAt.comp_hasDerivAt b e

theorem simple {g : ℝ → ℝ} {d : ℝ} (s : ContDiffAt ℝ ∞ F (a,b))
    (h : (fun x => F (a,x) ⊤) =ᶠ[𝓝 b] g) (e : HasDerivAt g d b) (u : d≠0) :
    slope F a b ⊤≠0 := by
  have k := (derivative (n:=⊤) (s.differentiableAt (by simp))).unique
    (e.congr_of_eventuallyEq h)
  exact k.symm ▸ u

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.derivative
#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.simple

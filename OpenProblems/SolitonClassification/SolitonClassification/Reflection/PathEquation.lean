import SolitonClassification.Reflection.PathInputs

/-! # The nonlinear integral equation with a free path as forcing -/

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

abbrev Input (P E : Type) [TopologicalSpace P] [TopologicalSpace E] := Path P × Path E

def arguments : Input P E × Path E →L[ℝ] Path (P × E) :=
  assemble.comp (((ContinuousLinearMap.fst ℝ (Path P) (Path E)).comp
    (ContinuousLinearMap.fst ℝ (Input P E) (Path E))).prod
    (ContinuousLinearMap.snd ℝ (Input P E) (Path E)))

omit [CompleteSpace E] in
theorem arguments_apply (a : Input P E × Path E) (p : Domain) :
    arguments a p=(a.1.1 p,a.2 p) := rfl

def equation (F : P × E → V) (v : Input P E × Path E) : Path E :=
  v.2-b.integral (post F (arguments v))-v.1.2

variable (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) {v : Input P E × Path E}
    (h : arguments v∈domain Domain U)
include i s h

theorem equation_cd : ContDiffAt ℝ ∞ (b.equation F) v := by
  have k := (smooth i s).contDiffAt ((domain_open i).mem_nhds h)
  exact (contDiffAt_snd.sub (b.integral.contDiff.contDiffAt.comp v
    (k.comp v (arguments (P:=P) (E:=E)).contDiff.contDiffAt))).sub contDiffAt_fst.snd

theorem equation_d :
    HasFDerivAt (b.equation F)
      (ContinuousLinearMap.snd ℝ (Input P E) (Path E)-
        b.integral.comp ((act (post (fderiv ℝ F) (arguments v))).comp arguments)-
        (ContinuousLinearMap.snd ℝ (Path P) (Path E)).comp
          (ContinuousLinearMap.fst ℝ (Input P E) (Path E))) v :=
  ((hasFDerivAt_snd).sub (b.integral.hasFDerivAt.comp v
    ((derivative i s h).hasFDerivAt.comp v (arguments (P:=P) (E:=E)).hasFDerivAt))).sub
    (hasFDerivAt_snd.comp v hasFDerivAt_fst)

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.arguments_apply
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.equation_cd
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.equation_d

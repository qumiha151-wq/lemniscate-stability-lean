import SolitonClassification.Gap.SlowTransport

/-! # Cubic corrector and fourth-degree bound for the slow remainder -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


def mean (t : ℝ) := coord (drift.re (s.A.x t) (s.A.y t)) (drift.im (s.A.x t) (s.A.y t))
def third (t : ℝ) := coord (reverseSample secondRe s t) (reverseSample secondIm s t)
def slowPart (t : ℝ) := coord (Degree.re.transport.choose s t) (Degree.im.transport.choose s t)

theorem mean_eq (t : ℝ) : s.mean t=coord (averaged secondRe s t) (averaged secondIm s t) := by
  rw [mean,averaged,averaged,(second_mean _ _).1,(second_mean _ _).2]

theorem third_d (t : ℝ) :
    HasDerivAt s.third ((s.σ t:ℂ)*(s.slowPart t+s.A.phaseSpeed s.ε t*(s.mean t-s.second t))) t := by
  have v := coord_d (Degree.re.transport.choose_spec.2 s t) (Degree.im.transport.choose_spec.2 s t)
  rw [coord_add,coord_scale,coord_sub] at v
  rw [s.mean_eq]
  exact v

end Support

namespace Estimate

theorem second : RegularSize 3 Support.second :=
  pair (lift Degree.re.size.1) (lift Degree.im.size.1)

theorem third : RegularSize 3 Support.third :=
  pair (lift Degree.re.size.2) (lift Degree.im.size.2)

theorem slow : RegularSize 4 Support.slowPart :=
  pair (lift Degree.re.transport.choose_spec.1) (lift Degree.im.transport.choose_spec.1)

theorem mean : RegularSize 3 Support.mean := by
  have h {F : ℝ → ℝ → Wave} (v : Degree 3 F) : Size 3 (averaged F) := by
    induction v with
    | term c P =>
      unfold averaged
      simp only [map_smul,smul_eq_mul]
      exact c.size.mul (Size.const (avg P))
    | add _ _ a b =>
      unfold averaged
      simp only [map_add]
      exact a.add b
  rw [show Support.mean=fun s t => coord (averaged secondRe s t) (averaged secondIm s t) from
    funext fun s => funext s.mean_eq]
  exact pair (lift (h Degree.re)) (lift (h Degree.im))

end Estimate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.third_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.third
#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.slow
#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.mean

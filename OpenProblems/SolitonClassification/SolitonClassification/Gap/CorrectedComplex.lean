import SolitonClassification.Gap.ThirdWeight

/-! # Averaged energy identity with separate rotating and fast errors -/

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


def core (t : ℝ) := s.localPair t+s.p.D*s.weight t*s.gain t*s.third t
def E (t : ℝ) := s.perturbed t+s.cubicTerm t
def tail (t : ℝ) := s.perturbation t+s.gain t*s.fourth t

theorem cubic_d (t : ℝ) :
    HasDerivAt s.cubicTerm ((s.σ t:ℂ)*s.p.D*s.phase t*s.weight t*
        (s.mean t-s.second t+s.gain t*s.fourth t)) t := by
  have h : s.cubicTerm=fun t =>
      s.p.D*s.phase t*s.weight t*((s.gain t:ℂ)*s.third t) := by
    funext x
    rw [cubicTerm,mul_assoc _ (s.gain x:ℂ)]
  rw [h]
  apply ((((s.phase_d t).const_mul s.p.D).mul (s.weight_d t)).mul
    (s.weighted_third t)).congr_deriv
  simp only [Pi.mul_apply,fourth,spinRate]
  ring

theorem E_d (t : ℝ) :
    HasDerivAt s.E ((s.σ t:ℂ)*s.p.D*s.phase t*s.weight t*(s.mean t+s.tail t)) t := by
  apply ((s.perturbed_d t).add (s.cubic_d t)).congr_deriv
  rw [tail]
  ring

theorem E_eq (t : ℝ) : s.E t=s.phase t*s.core t := by
  rw [E,s.factor,cubicTerm,core]
  ring

end Support

namespace Estimate

theorem fourth : RegularSize 4 Support.fourth := by
  have i : RegularSize 1 (fun s t => 2*s.decayRate t) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Support.decayRate] using
      lift (Size.radial.scale 2)
  exact ((i.add spin).mul third).add (slow.add (fast.mul (mean.sub second)))

end Estimate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.E_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.E_eq
#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.fourth

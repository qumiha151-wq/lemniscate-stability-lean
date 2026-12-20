import SolitonClassification.Gap.CoreExpansion

/-! # The physical corrected energy has the limiting principal value after removing the phase -/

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

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem series (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).series (t n)) atTop (𝓝 0) := by
  have h := a.suppress Estimate.part₁ (by decide) t
  have i := a.suppress (Estimate.part₂.sub (Estimate.anti.raised (by decide))) (by decide) t
  have j := a.suppress Estimate.third (by decide) t
  simpa only [Support.series,pow_one,zero_add,Complex.ofReal_pow] using (h.add i).add j

end Regime

namespace Spot
variable {s : ℕ → Support} {t : ℕ → ℝ} {k : ℝ} (o : Spot s t)

theorem stress : Tendsto (fun n => (s n).A.w (t n)) atTop (𝓝 (o.R^2)) :=
  (o.radius.pow 2).congr fun n => (s n).eq _

theorem core (a : Regime s) : Tendsto (fun n => (s n).core (t n)) atTop (𝓝 o.Z) := by
  have w := (a.factor.sub_const 1).const_mul (3*(γ:ℂ))
  have h := o.principal_limit.add (o.stress.ofReal.mul (w.add (a.factor.mul (a.series t))))
  rw [sub_self,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at h
  exact h.congr fun n => ((s n).core_eq _).symm

include o in
theorem modulus (a : Aligned s k) :
    Tendsto (fun n => ‖(s n).E (t n)‖) atTop (𝓝 (k^2)) := by
  have h := (o.core a.toRegime).norm
  rw [o.norm a] at h
  exact h.congr fun n => ((s n).E_norm _).symm

end Spot

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.core
#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.modulus

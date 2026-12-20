import SolitonClassification.Mirror.MarkedPath

/-! # The four observed coordinates on the common unit interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace Origin
variable {p : Profile} {x : ℝ} (o : Origin p x)
include o

variable (g : p.slow.Chart) (M : ℕ) (s : ℝ)

theorem traceX_d : HasDerivAt (traceX g x M)
    (traceRate g x M s*atPhase (X₁ (traceX g x M s) (traceY g x M s)) (phase M*s)) s := by
  have d := (o.free g (sampleTime g x M s)).dx.comp s (sample_d g x M s)
  rw [add_zero,o.sample, mul_right_comm,←retrace] at d
  exact d

theorem traceY_d : HasDerivAt (traceY g x M)
    (traceRate g x M s*atPhase (X₂ (traceX g x M s) (traceY g x M s)) (phase M*s)) s := by
  have d := (o.free g (sampleTime g x M s)).dy.comp s (sample_d g x M s)
  rw [add_zero,o.sample,mul_right_comm,←retrace] at d
  exact d

theorem traceW_d : HasDerivAt (traceW g x M)
    (traceRate g x M s*(-traceW g x M s*
      atPhase (W (traceX g x M s) (traceY g x M s)) (phase M*s))) s := by
  have d := (o.free g (sampleTime g x M s)).dw.comp s (sample_d g x M s)
  rw [o.sample,mul_right_comm,←retrace] at d
  apply (d.div_const (p.slow.w x)).congr_deriv
  rw [traceW];ring

theorem traceAngle_d : HasDerivAt (traceAngle g x M)
    (traceRate g x M s*(atPhase (B₂ (traceX g x M s) (traceY g x M s)) (phase M*s)/2)) s := by
  have d := (o.free g (sampleTime g x M s)).dψ.comp s (sample_d g x M s)
  rw [o.sample,mul_right_comm,←retrace] at d
  exact d.sub_const _

end Origin

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.traceX_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.traceY_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.traceW_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.traceAngle_d

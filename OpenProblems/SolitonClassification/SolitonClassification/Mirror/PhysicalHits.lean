import SolitonClassification.Mirror.SafePhase

/-! # Recover an exact solution of the five dimensional shooting problem -/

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

variable {g : p.slow.Chart} {M N : ℕ}

theorem solves (b : 0<M) (a : Admits p g x M) :
    Flight (markRatio p x,markTime p x M) M (observed g x M) := by
  rw [Flight,scales_finite]
  refine ⟨o.observed_init g M,fun s _ => a s,fun s _ => ?_⟩
  have k := at_count M (markTime p x M) (small M (markTime p x M)) (traceX g x M s)
    (traceY g x M s) (traceW g x M s) (traceAngle g x M s)
    (cumulative (traceDefect g x M) s) s (a s)
  rw [o.factor_eq g b] at k
  exact (o.observed_d g M s).hasDerivWithinAt.congr_deriv k.symm

theorem hits (b : 0<M) (a : Admits p g x M) (h : p.Runs g p.length M) :
    Hits (markRatio p x) (markTime p x M) M (observed g x M) :=
  ⟨div_pos (span_pos b) o.load_pos,o.solves b a,o.hit h⟩

theorem closes (b : 0<M) (a : Admits p g x M) (c : Counted N M p) {σ : ℝ}
    (h : Sign σ) (r : p.rotation=σ*N*(2*π)) :
    Closes σ (2*N) M (σ*markRatio p x) (markTime p x M) (observed g x M) := by
  constructor
  · rw [show σ*(σ*markRatio p x)=markRatio p x by rcases h with rfl|rfl <;> ring]
    exact o.hits b a (c.runs g)
  rw [show rotation (observed g x M)=p.rotation from o.half_lift (c.runs g),r,angleGoal]
  push_cast
  ring

end Origin

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.solves
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.hits
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.closes

import SolitonClassification.Limits.GeneratorLimit
import SolitonClassification.Limits.RotationSystem

/-! # Geometry inherited by every limiting trace -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

structure Trace (Y W : ℝ → ℂ) : Prop where
  yc : Continuous Y
  wc : Continuous W
  cap : ∀ t, ‖W t‖≤1
  peak : ‖W 0‖=1
  velocity : ∀ ⦃x⦄, 0<‖W x‖ → HasDerivAt Y (axis W x*γ) x
  first : ∀ ⦃x⦄, 0<‖W x‖ → HasDerivAt Y ((angular W x:ℂ)*companion W x) x
  second : ∀ ⦃x⦄, 0<‖W x‖ →
    HasDerivAt (companion W) (-(angular W x:ℂ)*Y x) x

theorem Profile.trace {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) : Trace Y W := by
  refine ⟨continuous_of_focus a.pos,continuous_of_focus a.stress,?_,?_,
    fun _ h => a.velocity h,fun _ h => a.position_d h,fun _ h => a.companion_d h⟩
  · intro t
    exact le_of_tendsto (a.value t).norm (Eventually.of_forall fun n => (p n).slow_unit t)
  · exact tendsto_nhds_unique (a.value 0).norm (tendsto_const_nhds.congr
      (fun n => (p n).slow_peak.symm))

def spanAt (W : ℝ → ℂ) (s : ℝ) := connectedComponentIn {x | 0<‖W x‖} s

variable {W : ℝ → ℂ} {x y : ℝ}

theorem start (h : 0<‖W x‖) : x∈spanAt W x := mem_connectedComponentIn h

theorem active (h : y∈spanAt W x) : 0<‖W y‖ := connectedComponentIn_subset {z | 0<‖W z‖} x h

theorem span_connected (W : ℝ → ℂ) (x : ℝ) : IsPreconnected (spanAt W x) :=
  isPreconnected_connectedComponentIn

theorem span_convex (W : ℝ → ℂ) (x : ℝ) : Convex ℝ (spanAt W x) :=
  convex_iff_ordConnected.mpr (span_connected W x).ordConnected

theorem extend_span (h : 0<‖W x‖) (k : y ∈ closure (spanAt W x))
    (u : 0<‖W y‖) : y∈spanAt W x := by
  have i := (span_connected W x).subset_closure (subset_insert y _)
    (insert_subset k subset_closure)
  exact i.subset_connectedComponentIn (mem_insert_of_mem y (start h))
    (insert_subset (show y∈{z | 0<‖W z‖} from u) (connectedComponentIn_subset _ _))
    (mem_insert ..)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.trace
#print axioms ClosedSimilarity.Limits.extend_span

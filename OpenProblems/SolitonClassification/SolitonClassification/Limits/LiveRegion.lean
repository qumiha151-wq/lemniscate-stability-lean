import SolitonClassification.Limits.UniqueLine

/-! # The components outside the simultaneous zero set -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def region (Y W : ℝ → ℂ) (s : ℝ) :=
  connectedComponentIn {x | 0<reach Y W x} s

variable {Y W : ℝ → ℂ} {s t : ℝ}

theorem reach_pos : 0<reach Y W s ↔ Y s≠0 ∨ W s≠0 := by
  have k : 0≤reach Y W s := Real.sqrt_nonneg _
  rw [lt_iff_le_and_ne,ne_comm,and_iff_right k,Ne,reach_zero_iff,not_and_or]

theorem member_region (h : 0<reach Y W s) : s∈region Y W s :=
  mem_connectedComponentIn h

theorem live (i : t∈region Y W s) : 0<reach Y W t :=
  connectedComponentIn_subset {x | 0<reach Y W x} s i

theorem extend_region (h : 0<reach Y W s) (k : t∈closure (region Y W s))
    (u : 0<reach Y W t) : t∈region Y W s := by
  have i := (show IsPreconnected (region Y W s) from isPreconnected_connectedComponentIn).subset_closure
    (subset_insert t _) (insert_subset k subset_closure)
  exact i.subset_connectedComponentIn (mem_insert_of_mem t (member_region h))
    (insert_subset (show t∈{x | 0<reach Y W x} from u) (connectedComponentIn_subset _ _))
    (mem_insert ..)

theorem span_in_region (i : t∈region Y W s) (j : 0<‖W t‖) :
    spanAt W t ⊆ region Y W s := by
  have u : region Y W s=region Y W t := connectedComponentIn_eq i
  rw [u]
  exact (span_connected W t).subset_connectedComponentIn (start j) fun _ k =>
    reach_pos.mpr (.inr (norm_pos_iff.mp (active k)))

theorem Chain.region_open (a : Chain Y W) (s : ℝ) : IsOpen (region Y W s) :=
  (isOpen_lt continuous_const a.reach_lipschitz.continuous).connectedComponentIn

theorem Chain.region_convex (Y W : ℝ → ℂ) (s : ℝ) : Convex ℝ (region Y W s) :=
  convex_iff_ordConnected.mpr isPreconnected_connectedComponentIn.ordConnected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.extend_region
#print axioms ClosedSimilarity.Limits.span_in_region
#print axioms ClosedSimilarity.Limits.Chain.region_open

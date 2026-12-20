import SolitonClassification.Ray.ConeLifetime

/-! # A globally continuous readout agreeing with the growing coordinate on the shooting interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def Shot.readout (x : Shot) (r : ℝ) := (x.jet (max 1 r)).u

theorem Shot.read {r : ℝ} (x : Shot) (p : 1000 ≤ r) : x.readout r = (x.jet r).u := by
  rw [readout,max_eq_right (by linarith : 1 ≤ r)]

theorem Shot.transfer {r : ℝ} (x : Shot) (p : 1000 ≤ r) {d : ℝ}
    (v : HasDerivAt (fun t => (x.jet t).u ^ 2) d r) :
    HasDerivAt (fun t => x.readout t ^ 2) d r := by
  apply v.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by linarith : 1 < r)] with t ht
  simp only [readout,max_eq_right (show 1 ≤ t from le_of_lt ht)]

theorem readC {X : Type*} [TopologicalSpace X] {c d r : X → ℝ}
    (u : Continuous c) (v : Continuous d) (s : Continuous r) :
    Continuous (fun t => (family (c t) (d t)).readout (r t)) := by
  have h : Continuous (fun t => max 1 (r t)) := continuous_const.max s
  have e : ∀ t, max 1 (r t) ≠ 0 := fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have k := h.pow 3
  exact (((kC u v k).div h e).add ((vC u v k).div (h.pow 2) (fun t => pow_ne_zero _ (e t)))).add
    ((FC u v k).div k (fun t => pow_ne_zero _ (e t)))

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.transfer
#print axioms ClosedSimilarity.Limits.Ray.readC

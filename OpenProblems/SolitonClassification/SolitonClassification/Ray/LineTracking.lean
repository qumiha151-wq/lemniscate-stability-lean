import SolitonClassification.Ray.LineBarrier

/-! # A uniform unscaled bound for the displacement from the limiting ray -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def trackCost (L : ℝ) := 7 + 2*L^3 + 32*L^4
namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem tracked (m : 2*L ≤ R) {r : ℝ} (i : r ∈ Icc L R) :
    ‖x.off (x.bearing R) (r^3)‖ ≤ |x.F 0| + 2*L^3 + (6+32*L^4) := by
  have p : 0 ≤ L := by linarith [h.start]
  have w := x.short (by positivity : 0 ≤ L^3) (x.bearing R)
  have a : ‖x.off (x.bearing R) (L^3)‖ ≤ |x.F 0| + 2*L^3 + allowance L R L :=
    w.trans (le_add_of_nonneg_right (allowance_start p _))
  have g := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => x.off (x.bearing R) (t^3)) (a := L) (b := R)
    (fun t _ => (x.doff3 _ t).continuousAt.continuousWithinAt)
    (fun t _ => (x.doff3 _ t).hasDerivWithinAt)
    (B := fun t => |x.F 0| + 2*L^3 + allowance L R t) a
    (fun t => (allowance_d L R t).const_add _) (fun _ ht => h.cost_bound m (Ico_subset_Icc_self ht)) i
  exact g.trans (add_le_add le_rfl (allowance_bound h.start m i))

theorem tracking (m : 2*L ≤ R) (f : |x.F 0| ≤ 1) (s) (i : s ∈ Icc 0 (R^3)) :
    ‖x.X s - (s:ℂ)*unitDir (x.bearing R)‖ ≤ trackCost L := by
  unfold trackCost
  rcases le_total s (L^3) with o | o
  · change ‖x.off (x.bearing R) s‖ ≤ _
    linarith only [x.short i.1 (x.bearing R),f,o,show 0 ≤ L^4 by positivity]
  · obtain ⟨r,j,rfl⟩ := cube_cover h.order (show s ∈ Icc (L^3) (R^3) from ⟨o,i.2⟩)
    apply (h.tracked m j).trans
    linarith only [f]

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Strip.tracking

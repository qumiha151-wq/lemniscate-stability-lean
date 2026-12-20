import RadialCentroid.RotatedState

/-! # The actual smooth closed geometric flow for each profile -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid

open CentroidEscape
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

def solution : ℝ → ℝ → Plane :=
  coherentExpandingCurve (orbit_field p) (repeats p) p.length_pos.ne'

def globalFEF (P : ℝ) (x : ℝ → ℝ → Plane) : Prop :=
    0 < P ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => x z.1 z.2) {z | -1/4 < z.1} ∧
    (∀ t, Function.Periodic (x t) P ∧ ContDiff ℝ ∞ (x t)) ∧
    (∀ t, 0 ≤ t → ∀ s, 0 < ‖deriv (x t) s‖) ∧
    (∀ t, 0 ≤ t → ∀ s, HasDerivAt (fun r => x r s)
        ((-curveElasticForce (x t) s) • curveUnitNormal (x t) s) t)

theorem flow_law : globalFEF p.length (solution p) := by
  have v := orbit_field p
  have h := repeats p
  have i := p.length_pos.ne'
  refine ⟨p.length_pos,?_,?_,?_,?_⟩
  · exact fun _ ht => (coherentExpandingCurve_joint_smoothAt v h i ht).contDiffWithinAt
  · exact fun t => ⟨coherentExpandingCurve_periodic v h i t,
      coherentExpandingCurve_spatial_smooth v h i t⟩
  · exact fun _ ht s => reparametrized_spatial_speed_pos v (speed p) h i ht s
  · exact fun _ ht s => coherentExpandingCurve_geometric_FEF v (speed p) h i ht s

theorem initial (s : ℝ) : solution p 0 s =
    planePair (p.z.x.X s).im (-(p.z.x.X s).re) :=
  coherentExpandingCurve_initial (orbit_field p) (repeats p) p.length_pos.ne' s

theorem centroid_x {t : ℝ} (ht : 0 ≤ t) :
    curveCentroidX p.length (solution p t) = (1+4*t)^(1/4:ℝ) * halfMean p := by
  rw [solution,coherentExpandingCurve_centroid (orbit_field p) (speed p)
    (repeats p) p.length_pos.ne' ht,expandingCurve_centroid_x (orbit_field p) (speed p) ht]
  exact congrArg (expanderRadius t * ·) (ordinate_mean p)

theorem escapes (h : 0 < halfMean p) :
    Tendsto (fun t => curveCentroidX p.length (solution p t)) atTop atTop := by
  apply (positive_centroid_escapes h).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (centroid_x p ht).symm

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.flow_law
#print axioms ClosedSimilarity.Limits.Ray.Centroid.initial
#print axioms ClosedSimilarity.Limits.Ray.Centroid.centroid_x
#print axioms ClosedSimilarity.Limits.Ray.Centroid.escapes

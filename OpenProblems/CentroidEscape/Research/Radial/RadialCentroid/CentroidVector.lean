import RadialCentroid.ExpandingFamily

/-! # The perpendicular component vanishes even after tangential reparametrization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid

open CentroidEscape
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

theorem vertical_zero : (∫ s in (0:ℝ)..p.length, orbit p s 1) = 0 := by
  have k (s : ℝ) : orbit p (p.length-s) 1 = -orbit p s 1 := by
    simp [orbit,(p.mirror s).2.1]
  have v := intervalIntegral.integral_comp_sub_left (a:=0) (b:=p.length)
    (fun s => orbit p s 1) p.length
  simp only [sub_self,sub_zero,k,intervalIntegral.integral_neg] at v
  linarith

def curveMean (P : ℝ) (x : ℝ → Plane) : Plane :=
  planePair (curveCentroidX P x)
    (arclengthMean P (fun s => x s 1) (fun s => ‖deriv x s‖))

theorem centroid_y {t : ℝ} (ht : 0 ≤ t) :
    arclengthMean p.length (fun s => solution p t s 1)
      (fun s => ‖deriv (solution p t) s‖) = 0 := by
  let G := profileParameterData (orbit_field p) (repeats p) p.length_pos.ne'
  let τ := logarithmicTime t
  have hg := profileParameterData_periodic (orbit_field p) (repeats p) p.length_pos.ne'
  have a : Continuous (fun s => orbit p s 1) := continuous_iff_continuousAt.mpr
    fun s => (hasDerivAt_pi.mp (orbit_field p s) 1).continuousAt
  have b : Function.Periodic (fun s => orbit p s 1) p.length :=
    fun s => congrFun (repeats p s) 1
  have v := parameterFlow_periodic_integral G hg a b p.length_pos.ne' τ
  have w := reparametrized_expandingCurve_speed_ae (orbit_field p) (speed p) G τ ht
  have y : (∫ s in (0:ℝ)..p.length, solution p t s 1 * ‖deriv (solution p t) s‖) =
      ∫ s in (0:ℝ)..p.length, expanderRadius t ^ 2 *
        (orbit p (parameterFlow G τ s) 1 * deriv (parameterFlow G τ) s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [w] with s hs _
    change expandingCurve (orbit p) t (parameterFlow G τ s) 1 *
      ‖deriv (fun r => expandingCurve (orbit p) t (parameterFlow G τ r)) s‖ = _
    rw [hs]
    simp [expandingCurve,position,planePair]
    ring
  rw [arclengthMean,y,intervalIntegral.integral_const_mul,v,vertical_zero,mul_zero,zero_div]

theorem vector_law {t : ℝ} (ht : 0 ≤ t) :
    curveMean p.length (solution p t) =
      planePair ((1+4*t)^(1/4:ℝ) * halfMean p) 0 := by
  rw [curveMean,centroid_x p ht,centroid_y p ht]

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.centroid_y
#print axioms ClosedSimilarity.Limits.Ray.Centroid.vector_law

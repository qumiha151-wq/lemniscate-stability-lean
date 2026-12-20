import SolitonClassification.Ray.OvalOrigin

/-! # A continuous extension of the phase speed below the proven stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def rootAt (d w : ℝ) := √(2*max d w)
def tick (h d k w f : ℝ) :=
  h*rootAt d w/2 - (k/rootAt d w)*f/(2*max d w)

theorem root_pos {d : ℝ} (p : 0 < d) (w : ℝ) : 0 < rootAt d w :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (p.trans_le (le_max_left _ _)))

section
variable {X : Type*} [TopologicalSpace X] {h d k w f : X → ℝ}

theorem root_c (j : Continuous d) (s : Continuous w) :
    Continuous (fun t => rootAt (d t) (w t)) :=
  (continuous_const.mul (j.max s)).sqrt

theorem tick_c (a : Continuous h) (j : Continuous d) (b : Continuous k)
    (s : Continuous w) (i : Continuous f) (p : ∀ t, 0 < d t) :
    Continuous (fun t => tick (h t) (d t) (k t) (w t) (f t)) := by
  have v := root_c j s
  exact ((a.mul v).div_const _).sub (((b.div v (fun t => (root_pos (p t) _).ne')).mul i).div
    (continuous_const.mul (j.max s))
    (fun t => mul_ne_zero two_ne_zero ((p t).trans_le (le_max_left _ _)).ne'))

end

def traffic (z : Motion) (d t : ℝ) := tick z.h d (z.K t) (z.w t) (z.F t)
def liftPhase (z : Motion) (d t : ℝ) :=
  ovalStart (z.K 0/rootAt d (z.w 0)) + ∫ u in (0:ℝ)..t, traffic z d u

theorem traffic_cont (z : Motion) {d : ℝ} (p : 0 < d) : Continuous (traffic z d) :=
  tick_c continuous_const continuous_const z.K_c z.w_c z.F_c (fun _ => p)

theorem traffic_exact {z : Motion} {d t : ℝ} (h : d ≤ z.w t) :
    traffic z d t = z.clock t := by
  simp only [traffic,tick,rootAt,max_eq_right h,Motion.clock,Motion.m,Motion.r]

theorem lift_d (z : Motion) {d : ℝ} (p : 0 < d) (t : ℝ) :
    HasDerivAt (liftPhase z d) (traffic z d t) t := by
  have c := traffic_cont z p
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add _

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.tick_c
#print axioms ClosedSimilarity.Limits.Ray.traffic_exact
#print axioms ClosedSimilarity.Limits.Ray.lift_d

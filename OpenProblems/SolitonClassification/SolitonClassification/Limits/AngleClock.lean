import SolitonClassification.Limits.Trace

/-! # A continuous angle increasing along each nonzero component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def angleFrom (W : ℝ → ℂ) (s t : ℝ) := ∫ x in s..t, angular W x

theorem angle_self (W : ℝ → ℂ) (s : ℝ) : angleFrom W s s=0 := by simp [angleFrom]

theorem zero_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {S : Set ℝ} {s t : ℝ}
    (c : Convex ℝ S) (i : s ∈ S) (j : t ∈ S)
    (d : ∀ x∈S, HasDerivAt f 0 x) : f t=f s := by
  have e := c.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun _ => (0:E)) (fun x h => (d x h).hasDerivWithinAt)
    (fun _ _ => (norm_zero : ‖(0:E)‖=0).le) i j
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at e
  exact e

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem span_open (s : ℝ) : IsOpen (spanAt W s) :=
  (isOpen_lt continuous_const a.wc.norm).connectedComponentIn

theorem angular_c (s : ℝ) : ContinuousOn (angular W) (spanAt W s) :=
  continuousOn_const.div (a.wc.norm.sqrt.continuousOn)
    (fun _ h => (radius_pos (active h)).ne')

theorem angle_d (i : 0<‖W s‖) (j : t∈spanAt W s) :
    HasDerivAt (angleFrom W s) (angular W t) t := by
  have c := a.angular_c s
  have e := (span_connected W s).ordConnected.uIcc_subset (start i) j
  exact intervalIntegral.integral_hasDerivAt_right (c.mono e).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter (a.span_open s) c _ j)
    (c.continuousAt ((a.span_open s).mem_nhds j))

theorem rate_bound (h : 0<‖W t‖) : omega0 ≤ angular W t := by
  have i := radius_pos h
  have u : radius W t≤1 := by nlinarith [radius_sq W t,a.cap t]
  exact le_div_self omega0_pos.le i u
end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.angle_d

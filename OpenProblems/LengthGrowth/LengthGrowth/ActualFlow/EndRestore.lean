import LengthGrowth.ActualFlow.EndSolve
import LengthGrowth.ActualFlow.ScaleRestore

/-! Recovery of the physical evolution from the reduced curvature equation.
At positive times continuity of the length velocity at the evaluation
point is enough to differentiate the scalar integral equation. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

variable {a : Profile} {R : ℝ} {u : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

theorem LengthLaw.hasDerivAt (hb : LengthLaw a R u b)
    (hi : Integrable (lengthVelocity a R u b) half) {t : ℝ} (ht : 0 < t)
    (hc : ContinuousAt (lengthVelocity a R u b) t) :
    HasDerivAt b (lengthVelocity a R u b t) t := by
  have he : b =ᶠ[𝓝 t] (fun r => ∫ s in (0:ℝ)..r, lengthVelocity a R u b s) := by
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [hb.integral r, max_eq_left hr.le]
  have hj : IntervalIntegrable (lengthVelocity a R u b) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (show IntegrableOn _ (Ioi (0:ℝ)) volume from hi).mono_set fun _ hx => hx.1
  exact (intervalIntegral.integral_hasDerivAt_right hj
    ⟨Ioi 0, Ioi_mem_nhds ht, hi.aestronglyMeasurable⟩ hc).congr_of_eventuallyEq he

theorem LengthLaw.restore (hb : LengthLaw a R u b) (h : Matching.Front a)
    (hw : 0 < a.w) (hR : 2 ≤ R) (hi : Integrable (lengthVelocity a R u b) half)
    {t : ℝ} (ht : 0 < t) (hc : ContinuousAt (lengthVelocity a R u b) t)
    (hu : ContDiff ℝ 4 (u t))
    (hj : ∀ x ∈ Icc 0 (lengthAt R a.w t), DifferentiableAt ℝ (Function.uncurry u) (t,x))
    (hm : mixed (lengthAt R a.w t) (u t))
    (he : ∀ x ∈ Icc 0 (lengthAt R a.w t),
      deriv (fun r => u r x) t - referenceOp a (lengthAt R a.w t) (u t) x =
        scaleSource a (lengthAt R a.w t) (b t) (u t) x) :
    originalAt (fun r => lengthAt R a.w r + b r) (reconstruct a (lengthAt R a.w) b u) t := by
  have hL : 2 ≤ lengthAt R a.w t :=
    hR.trans (le_add_of_nonneg_right (mul_nonneg hw.le (le_max_right _ _)))
  have hs : 1 ≤ lengthAt R a.w t + b t := by linarith [(abs_le.mp (hb.small t)).1]
  have ha : affineAt a (lengthAt R a.w) b u t := ⟨hb.hasDerivAt hi ht hc, hm, he⟩
  exact ha.restore_original h (by linarith) (hb.small t) hs (length_deriv R a.w ht) hu hj

#print axioms LengthLaw.hasDerivAt
#print axioms LengthLaw.restore

end LengthGrowth.RotatingFront.Rows.Join

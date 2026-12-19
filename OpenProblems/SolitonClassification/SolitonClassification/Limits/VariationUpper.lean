import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation

/-! # Upper variation bound by the integral of absolute velocity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem variation_le_integral {f : ℝ → ℝ} {C : NNReal} (h : LipschitzWith C f)
    {a b : ℝ} (l : a≤b) :
    variationOnFromTo f univ a b ≤ ∫ t in a..b, |deriv f t| := by
  have ac (s t : ℝ) : AbsolutelyContinuousOnInterval f s t :=
    h.lipschitzOnWith.absolutelyContinuousOnInterval
  have j (s t : ℝ) : IntervalIntegrable (fun x => |deriv f x|) volume s t :=
    (ac s t).intervalIntegrable_deriv.abs
  have d (s t : ℝ) (p : s≤t) : 0 ≤ ∫ x in s..t, |deriv f x| :=
    intervalIntegral.integral_nonneg p fun _ _ => abs_nonneg _
  rw [variationOnFromTo.eq_of_le f univ l,univ_inter]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_)
    (ENNReal.toReal_ofReal (d a b l)).le
  apply iSup_le
  rintro ⟨n,⟨u,hu,v⟩⟩
  have e (i : ℕ) : u i ≤ u (i+1) := hu (Nat.le_succ i)
  calc
    (∑ i∈Finset.range n, edist (f (u (i+1))) (f (u i))) ≤
        ∑ i∈Finset.range n, ENNReal.ofReal (∫ x in u i..u (i+1), |deriv f x|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist,Real.dist_eq,←(ac _ _).integral_deriv_eq_sub]
      exact ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs (e i))
    _ = ENNReal.ofReal (∫ x in u 0..u n, |deriv f x|) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => d _ _ (e i)),
        intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => j _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (intervalIntegral.integral_mono_interval (v 0).1 (hu (Nat.zero_le n)) (v n).2
        (Eventually.of_forall fun _ => abs_nonneg _) (j a b))

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.variation_le_integral

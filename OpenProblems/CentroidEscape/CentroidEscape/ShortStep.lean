import CentroidEscape.ShortArc
import CentroidEscape.ShortBudget

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open MetricStability

namespace Segment
variable {p : Segment} {u v : Node} {n : ℕ} {f : ℝ → WeightedState}

theorem follow (a : p.Valid u v) (n1 : n+1 ≤ 24)
    (d : ∀ t ∈ Icc 0 step, HasDerivAt f (clippedField (f t)) t)
    (b : metricNorm (f 0-nodeValue u) ≤ budget n) :
    ∀ t ∈ Icc 0 step, metricNorm (f t-p.curve t) ≤ budget (n+1) := by
  have hs := step_bounds
  have b0 : metricNorm (f 0-p.curve 0) ≤ budget n := by rwa [p.begin_at a]
  have q : ∀ t ∈ Icc 0 step,
      gronwallBound (metricNorm (f 0-p.curve 0)) (39/20) (34*(1/10^35)) t ≤ budget (n+1) :=
    fun _ h => advance h.1 (h.2.trans hs.2.1.le) (metricNorm_nonneg _) b0
  have last : gronwallBound (metricNorm (f 0-p.curve 0)) (39/20) (34*(1/10^35)) step < 1/2000 :=
    lt_of_le_of_lt ((q step (right_mem_Icc.mpr hs.1.le)).trans (budget_small n1)) (by norm_num)
  have h := metric_residual_tube_of_weighted (g:=p.curve) (g':=p.velocity) hs.1.le
    (show (0:ℝ)≤1/10^35 by norm_num) d
    (fun t _ => (p.dif t).continuousAt.continuousWithinAt)
    (fun t _ => (p.dif t).hasDerivWithinAt)
    (p.inner a) (fun t h => p.defect_step a t (Ico_subset_Icc_self h)) last
  exact fun t ht => (h.2 t ht).trans (q t ht)

theorem propagate (a : p.Valid u v) (n1 : n+1 ≤ 24)
    (d : ∀ t ∈ Icc 0 step, HasDerivAt f (clippedField (f t)) t)
    (b : metricNorm (f 0-nodeValue u) ≤ budget n) :
    (∀ t ∈ Icc 0 step, f t ∈ innerWeightedTube) ∧
    metricNorm (f step-nodeValue v) ≤ budget (n+1) := by
  have h := follow a n1 d b
  constructor
  · intro t ht i ne
    have e := ((weightedNorm_le_metricNorm _).trans (h t ht)).trans (budget_small n1)
    have q := (norm_le_pi_norm (f t-p.curve t) i).trans e
    rw [Real.norm_eq_abs,Pi.sub_apply] at q
    have s := abs_sub_abs_le_abs_sub (f t i) (p.curve t i)
    linarith only [s,q,p.box a t ht i ne]
  · rw [← p.end_at a]
    exact h step (right_mem_Icc.mpr step_bounds.1.le)

end Segment

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Segment.propagate

import SolitonClassification.Limits.MovingAngles

/-! # Scaled contrasts of lifted headings have a limit at any separation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

def turn (r : ℝ) (z : ℝ → Body) := sumTo r (twist ∘ z)

theorem turn_c (r : ℝ) {z : ℝ → Body} (c : Continuous z) :
    Continuous (turn r z) := continuous_iff_continuousAt.mpr fun t =>
  (cumulative_d (scan_c r (twist_cd.continuous.comp c)) t).continuousAt

theorem turn_limit {q : ℝ} {r : ℕ → ℝ} {z : ℕ → ℝ → Body}
    (a : Tendsto r atTop atTop) (j : ∀ n, Continuous (z n))
    (d : ∀ t, Tendsto (fun p => z p.1 p.2) (focus t) (𝓝 (rest q))) (x : ℝ) :
    Tendsto (fun p => turn (r p.1) (z p.1) p.2) (focus x) (𝓝 (heading q x)) := by
  have h := primitive_limit (F:=fun _ => twist (rest q)) a
    (fun n => twist_cd.continuous.comp (j n))
    (fun t => (twist_cd.continuous.tendsto _).comp (d t)) x
  have e : cumulative (fun _ => avg (twist (rest q))) x=heading q x := by
    rw [cumulative,intervalIntegral.integral_const,sub_zero,twist_mean,smul_eq_mul]
    simp only [rest,body,heading];ring
  rw [e] at h
  exact h

theorem difference (r c : ℝ) {z y : ℝ → Body} (i : Continuous z) (j : Continuous y) (t : ℝ) :
    sumTo r (fun s => c • (twist (z s)-twist (y s))) t=c*(turn r z t-turn r y t) := by
  have b := scan_c r (twist_cd.continuous.comp i)
  have h := scan_c r (twist_cd.continuous.comp j)
  rw [turn,turn,sumTo,sumTo,sumTo,cumulative,cumulative,cumulative,
    ←intervalIntegral.integral_sub (b.intervalIntegrable _ _) (h.intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  rfl

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.turn_c
#print axioms ClosedSimilarity.Limits.Selected.Response.turn_limit
#print axioms ClosedSimilarity.Limits.Selected.Response.difference

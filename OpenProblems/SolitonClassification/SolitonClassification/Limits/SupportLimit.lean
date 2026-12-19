import SolitonClassification.Limits.ScalarPeriod

/-! # Measured periods cannot collapse in the degenerate limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem scalar_period {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (f : ∀ n, Function.Periodic (p n).slow.w (u n)) :
    Function.Periodic (fun t => ‖W t‖) L := by
  intro t
  have v := (a.norm (t+L)).comp (tendsto_id.prodMk (l.const_add t))
  exact tendsto_nhds_unique v (((a.value t).norm).congr fun n => (f n t).symm)

theorem positive_period {u : ℕ → ℝ} {L : ℝ} (e : Y 0=0)
    (l : Tendsto u atTop (𝓝 L)) (h : ∀ n, 0<u n)
    (f : ∀ n, Function.Periodic (p n).slow.w (u n)) : 0<L := by
  have k : Chain Y W := ⟨Profile.full_trace a,e⟩
  let b := rightEnd W 0
  have j : W b=0 := (k.endpoints k.center).2.2.2
  have r := ge_of_tendsto l (Eventually.of_forall fun n => (h n).le)
  refine r.lt_of_ne ?_
  intro g
  subst L
  choose v hv d using fun n => (f n).exists_mem_Ico (h n) b 0
  have t : Tendsto v atTop (𝓝 0) := squeeze_zero (fun n => (hv n).1)
    (fun n => (by simpa only [zero_add] using (hv n).2.le)) l
  have m := tendsto_nhds_unique ((a.value b).norm)
    (((a.norm 0).comp (tendsto_id.prodMk t)).congr fun n => (d n).symm)
  rw [j,norm_zero,k.peak] at m
  exact zero_ne_one m

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.scalar_period
#print axioms ClosedSimilarity.Limits.Convergence.positive_period

import SolitonClassification.Limits.ComparisonScale

/-! # Exact matching of every sufficiently high single-cycle profile to the analytic branch -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem Family.match_limit {q : ℝ} (f : Family q) {p : ℕ → Profile}
    (g : ∀ n, (p n).slow.Chart)
    (h : Tendsto (fun n => (p n).slow.rate) atTop atTop)
    (m : Near (fun n => state (p n)) (circle q))
    (b : ∀ n, (p n).a=1)
    (j : ∀ n, (p n).TwoRoots)
    (v : ∀ n, Regular (parameter (g n)) (f.offset (parameter (g n))) (f.wave (parameter (g n)))) :
    ∀ᶠ n in atTop, path (p n) (g n)=
      comparePath (p n).slow.rate (relativeScale (g n)) (f.wave (parameter (g n))) := by
  obtain ⟨u,l⟩ := parameter_limits g h m
  have n := f.analytic_wave.continuousAt.tendsto.comp l
  rw [f.at_zero] at n
  have k := compare_near u n (fun n => (p n).slow.rate)
  have w : Near (fun n => path (p n) (g n)) (circle q) :=
    fun δ d => (m δ d).mono fun n a t => a ((g n).time t)
  have a := fun n => at_parameter (g n) (v n)
  refine single_unique h f.root w k (fun n => actual _ _) (fun n => (a n).trajectory)
    (fun n => ((p n).single_iff _).mpr (j n))
    (fun n => compare_period (p n).slow.rate_pos _ _) b (fun n => ⟨0,?_⟩)
  rw [(a n).scaled_zero,relativeScale,Real.sq_sqrt ((g n).live _).le]
  rfl

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.match_limit

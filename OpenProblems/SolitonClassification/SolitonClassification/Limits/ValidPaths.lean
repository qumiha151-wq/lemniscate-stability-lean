import SolitonClassification.Limits.SolvedRates

/-! # A uniform positive floor on both time factors along the analytic solution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

structure Regular (e y : ℝ) (z : Box) : Prop extends Solved e y z where
  small : 0<e
  first : ∀ t, 1/2≤u z t
  second : ∀ t, 1/2≤h z t

theorem uniform_one {ι : Type} {l : Filter ι} {f : ι → Wave}
    (a : Tendsto f l (𝓝 1)) : ∀ᶠ i in l, ∀ t, 1/2≤atPhase (f i) t := by
  filter_upwards [Metric.tendsto_nhds.mp a (1/2) (by norm_num)] with i k
  rw [dist_eq_norm] at k
  intro t
  have j : ‖atPhase (f i) t-1‖<1/2 := (at_bound (f i-1) t).trans_lt k
  rw [Real.norm_eq_abs] at j
  linarith [(abs_lt.mp j).1]

theorem regular_graph {q : ℝ} (h : q^2=3*γ) :
    ∃ (y : ℝ → ℝ) (z : ℝ → Box), AnalyticAt ℝ y 0 ∧ AnalyticAt ℝ z 0 ∧
    y 0=q ∧ z 0=base q ∧ ∀ᶠ e in 𝓝 0, 0<e → Regular e (y e) (z e) := by
  obtain ⟨y,z,i,j,k,b,m⟩ := solve_average h
  have r := j.continuousAt.tendsto
  rw [b] at r
  refine ⟨y,z,i,j,k,b,?_⟩
  filter_upwards [m,uniform_one r.snd_nhds.snd_nhds.fst_nhds,uniform_one r.snd_nhds.snd_nhds.snd_nhds] with e a c d
  exact fun p => ⟨a,p,c,d⟩

theorem Regular.time_floor {e y : ℝ} {z : Box} (a : Regular e y z) (t : ℝ) :
    1/4≤lapse z t := by
  rw [lapse_eq]
  nlinarith [a.first t,a.second t]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.regular_graph
#print axioms ClosedSimilarity.Limits.Branch.Regular.time_floor

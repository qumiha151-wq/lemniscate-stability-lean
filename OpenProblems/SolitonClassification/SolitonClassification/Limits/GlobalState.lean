import SolitonClassification.Limits.PhysicalState

/-! # A moving bounded period upgrades local convergence to uniform convergence on the line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Profile.state_period (p : Profile) {u : ℝ} (h : p.SupportLap u) :
    Function.Periodic (Phased.state p) u := by
  intro t
  simp only [Phased.state,p.along_period h _,p.across_period h _,p.w_period h _]

theorem global_period_limit {f : ℕ → ℝ → Phased.State} {u : ℕ → ℝ} {z : Phased.State}
    (c : ∀ x, Tendsto (fun p => f p.1 p.2) (focus x) (𝓝 z))
    (i : ∀ n, 0<u n) (v : ∀ n, Function.Periodic (f n) (u n)) {L : ℝ}
    (l : Tendsto u atTop (𝓝 L)) : Phased.Near f z := by
  intro δ d
  by_contra g
  obtain ⟨φ,j,b⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp g).and_eventually (l.eventually_lt_const (lt_add_one _)))
  choose x h using fun n => not_forall.mp (b n).1
  choose t r e using fun n => (v (φ n)).exists_mem_Ico (i _) (x n) 0
  simp only [zero_add] at r
  have m (n : ℕ) : t n∈Icc 0 (L+1) := ⟨(r n).1,((r n).2.trans (b n).2).le⟩
  obtain ⟨y,_,ψ,o,u⟩ := isCompact_Icc.tendsto_subseq m
  have a := (c y).comp ((j.tendsto_atTop.comp o.tendsto_atTop).prodMk u)
  obtain ⟨n,k⟩ := (Metric.tendsto_nhds.mp a δ d).exists
  exact h (ψ n) (by rw [e];exact k)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.global_period_limit

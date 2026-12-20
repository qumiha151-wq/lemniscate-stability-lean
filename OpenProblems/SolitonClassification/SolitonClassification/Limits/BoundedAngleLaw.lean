import SolitonClassification.Limits.MeasuredEstimate

/-! # A uniform bounded rotation law with no assumed ellipse or convergent subsequence -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem bounded_rotation {δ ε : ℝ} (d : 0<δ) (i : 0<ε) (B : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → ¬p.TwoRoots → ∀ u,
      Returns δ B p u → Estimate p u ε := by
  apply by_large_sequence
  intro p h f
  push Not at f
  choose u m b using fun n => (f n).2
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := Returns.compact m d h
  obtain ⟨n,j⟩ := (a.measured_estimate e l (fun n => (m _).lap)
    (fun n => (f _).1) d (fun n => (m _).floor) i).exists
  exact b (φ n) j

variable {δ B : ℝ} {p : ℕ → Profile} {u : ℕ → ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (b : ∀ᶠ n in atTop, ¬(p n).TwoRoots ∧ Returns δ B (p n) (u n))
include d h b

theorem uniform_estimate {ε : ℝ} (i : 0<ε) : ∀ᶠ n in atTop, Estimate (p n) (u n) ε := by
  obtain ⟨R,g⟩ := bounded_rotation d i B
  filter_upwards [b,h.eventually (eventually_ge_atTop R)] with n j k
  exact g _ k j.1 _ j.2

theorem asymptotic :
    (∀ᶠ n in atTop, 1≤turns (p n) (u n) ∧ Counted (p n) (u n)) ∧
    Tendsto (fun n => miss (p n) (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => massError (p n) (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => stressError (p n) (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => countError (p n) (u n)) atTop (𝓝 0) := by
  refine ⟨(uniform_estimate d h b zero_lt_one).mono fun _ m => ⟨m.positive,m.counted⟩,?_⟩
  simp only [Metric.tendsto_nhds,Real.dist_eq,sub_zero]
  exact ⟨fun _ i => (uniform_estimate d h b i).mono fun _ m => m.winding,
    fun _ i => (uniform_estimate d h b i).mono fun _ m => m.mass,
    fun _ i => (uniform_estimate d h b i).mono fun _ m => m.stress,
    fun _ i => (uniform_estimate d h b i).mono fun _ m => m.inflection⟩

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.bounded_rotation
#print axioms ClosedSimilarity.Limits.Selected.asymptotic

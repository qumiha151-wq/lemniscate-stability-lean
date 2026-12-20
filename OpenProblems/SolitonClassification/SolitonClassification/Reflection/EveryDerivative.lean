import SolitonClassification.Reflection.SmoothLimits

/-! # Uniform convergence on compact sets in every fixed derivative order -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℕ → ℝ → E} {y : ℝ → E} {a : ℝ}

theorem Compatible.all (h : Compatible f y a) (k : ℕ) :
    Compatible (fun j => iteratedDeriv k (f j)) (iteratedDeriv k y) a := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.diff

theorem Compatible.together (h : Compatible f y a) :
    Tendsto (fun x : ℕ × ℝ => f x.1 x.2) (near a) (𝓝 (y a)) := by
  obtain ⟨F,c,e⟩ := h
  rw [c.self_of_nhds.2]
  exact ((c.self_of_nhds.1.continuousAt.tendsto.comp tendsto_snd).eval
    (ENat.tendsto_natCast_nhds_top.comp tendsto_fst)).congr' (e.mono fun _ l => l.symm)

theorem Compatible.smooth (h : Compatible f y a) : ContDiffAt ℝ ∞ y a := by
  obtain ⟨F,c,_⟩ := h
  exact ((ContinuousMap.evalCLM ℝ (⊤:Index) (M:=E)).contDiff.contDiffAt.comp a
    c.self_of_nhds.1).congr_of_eventuallyEq (c.mono fun _ e => e.2)

theorem compact_derivatives {K : Set ℝ} (k : IsCompact K)
    (s : ∀ t∈K, Compatible f y t) (n : ℕ) :
    TendstoUniformlyOn (fun j => iteratedDeriv n (f j)) (iteratedDeriv n y) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε i
  apply compact_tail k
  intro a h
  have c := (s a h).all n
  have v := (c.smooth.continuousAt.tendsto.comp tendsto_snd).dist c.together
  rw [dist_self] at v
  exact v.eventually (gt_mem_nhds i)

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.Compatible.together
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.compact_derivatives

import SolitonClassification.Reflection.SmoothAveraging

/-! # Uniform convergence in path norm for compact sets of paths -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fiber_c : Continuous (fun p : Index × Path E => fiber p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.snd.eval (continuous_fst.fst.prodMk continuous_snd)

theorem uniform_fibers {K : Set (Path E)} (h : IsCompact K) {ε : ℝ} (i : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z∈K, ‖fiber n z-fiber ⊤ z‖<ε := by
  have c : Continuous (fun p : Index × Path E => ‖fiber p.1 p.2-fiber ⊤ p.2‖) :=
    (fiber_c.sub ((fiber ⊤).continuous.comp continuous_snd)).norm
  have b : ∀ᶠ n : Index in 𝓝 ⊤, ∀ z∈K, ‖fiber n z-fiber ⊤ z‖<ε := by
    apply h.eventually_forall_of_forall_eventually
    intro z _
    exact (c.tendsto (⊤,z)).eventually_lt_const (by simpa using i)
  exact ENat.tendsto_natCast_nhds_top.eventually b

theorem fiber_limit (z : Path E) :
    Tendsto (fun n : ℕ => fiber n z) atTop (𝓝 (fiber ⊤ z)) :=
  (z.curry.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.uniform_fibers
#print axioms ClosedSimilarity.Limits.Selected.Family.fiber_limit

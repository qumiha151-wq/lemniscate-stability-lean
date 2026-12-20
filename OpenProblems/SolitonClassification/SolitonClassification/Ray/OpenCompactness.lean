import SolitonClassification.Ray.WeightedBounds

/-! # Local compactness for open expander arcs from bounds at one time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem origin_compact {z : ℕ → Motion} (o : ∀ n, Origin (z n))
    (fast : Tendsto (fun n => (z n).h) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W, Convergence (z ∘ φ) Y W := by
  obtain ⟨φ,i,f,g⟩ := compact_family (f := fun n => packed (z n))
    (by norm_num : (0:ℝ) < 6) (fun n => (o n).packed_bound) (fun n => (o n).packed_lip)
  have d (t : ℝ) : Tendsto (fun p => state (z (φ p.1)) p.2) (focus t)
      (𝓝 (denom t • f t)) := by
    have y : Continuous denom := by unfold denom; fun_prop
    have c := (y.tendsto t).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    apply (c.smul (g t)).congr
    intro p
    exact smul_inv_smul₀ (denom_pos p.2).ne' (state (z (φ p.1)) p.2)
  refine ⟨φ,i,fun t => (denom t • f t).1,fun t => (denom t • f t).2,
    fast.comp i.tendsto_atTop,?_,fun t => (continuous_fst.tendsto _).comp (d t),
    fun t => (continuous_snd.tendsto _).comp (d t)⟩
  exact (tendsto_const_nhds (x := (1:ℂ))).congr (fun n => (o (φ n)).unit.symm)

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.origin_compact

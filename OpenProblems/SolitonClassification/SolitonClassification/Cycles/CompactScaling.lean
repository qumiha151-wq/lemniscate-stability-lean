import SolitonClassification.Cycles.LinearTransport

/-! # Compactify arbitrary errors while retaining their size -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shrink (x : E) := (1+‖x‖)⁻¹

omit [NormedSpace ℝ E] in
theorem shrink_pos (x : E) : 0<shrink x := by unfold shrink;positivity

theorem shrink_size (x : E) : shrink x+‖shrink x • x‖=1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (shrink_pos x)]
  have v : shrink x * (1+‖x‖)=1 := inv_mul_cancel₀ (by positivity)
  simpa only [mul_add,mul_one] using v

theorem compact_scale [ProperSpace E] (x : ℕ → E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t : ℝ, ∃ u : E, t+‖u‖=1 ∧
      Tendsto (fun n => shrink (x (φ n))) atTop (𝓝 t) ∧
      Tendsto (fun n => shrink (x (φ n)) • x (φ n)) atTop (𝓝 u) := by
  let X n := (shrink (x n),shrink (x n) • x n)
  have b (n) : X n∈Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    simp only [X,Real.norm_eq_abs,abs_of_pos (shrink_pos _)]
    have s := shrink_size (x n)
    exact max_le (s ▸ le_add_of_nonneg_right (norm_nonneg _))
      (s ▸ le_add_of_nonneg_left (shrink_pos _).le)
  obtain ⟨⟨t,u⟩,_,φ,m,h⟩ := (isCompact_closedBall _ _).tendsto_subseq b
  exact ⟨φ,m,t,u,tendsto_nhds_unique (h.fst_nhds.add h.snd_nhds.norm)
    (tendsto_const_nhds.congr fun _ => (shrink_size _).symm),h.fst_nhds,h.snd_nhds⟩

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.compact_scale

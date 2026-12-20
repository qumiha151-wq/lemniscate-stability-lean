import SolitonClassification.Cycles.FractionalEndpoint

/-! # Uniform tests along a compact parameter family -/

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

theorem compact_test {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {K : Set T} (b : IsCompact K) {P : ℕ → T → Prop}
    (h : ∀ x∈K, ∀ᶠ p in atTop ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ x∈K, P n x := by
  by_contra e
  have a : ∃ᶠ n in atTop, ∃ x∈K, ¬P n x := by
    simpa only [not_eventually,not_forall,exists_prop] using e
  obtain ⟨φ,i,v⟩ := extraction_of_frequently_atTop a
  choose x j k using v
  obtain ⟨y,u,ψ,r,f⟩ := b.tendsto_subseq j
  obtain ⟨n,w⟩ := (((i.tendsto_atTop.comp r.tendsto_atTop).prodMk f).eventually (h y u)).exists
  exact k (ψ n) w

theorem segment_zero {f g : ℕ → ℝ → E}
    (h : ∀ x∈Icc (0:ℝ) 1, ∀ᶠ p in focus x, HasDerivAt (f p.1) (g p.1 p.2) p.2)
    (v : ∀ x∈Icc (0:ℝ) 1, Tendsto (fun p => g p.1 p.2) (focus x) (𝓝 0)) :
    Tendsto (fun n => f n 1-f n 0) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε t
  have b (x) (u : x∈Icc (0:ℝ) 1) : ∀ᶠ p in focus x, ‖g p.1 p.2‖≤ε/2 :=
    (v x u).norm.eventually_le_const (by rw [norm_zero];positivity)
  filter_upwards [compact_test (P:=fun n x => HasDerivAt (f n) (g n x) x)
    isCompact_Icc h,compact_test (P:=fun n x => ‖g n x‖≤ε/2)
    isCompact_Icc b] with n d j
  have a := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x m => (d x m).hasDerivWithinAt) j (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rw [dist_zero_right]
  simpa only [sub_zero,norm_one,mul_one] using a.trans_lt
    (show ε/2*‖(1:ℝ)-0‖<ε by simpa using half_lt_self t)

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.segment_zero

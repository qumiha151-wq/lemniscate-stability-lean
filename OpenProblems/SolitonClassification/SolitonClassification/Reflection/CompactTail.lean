import SolitonClassification.Reflection.PhysicalEllipse

/-! # Turning neighbourhoods at large indices into a single compact tail -/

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

abbrev near (a : ℝ) := (atTop : Filter ℕ) ×ˢ 𝓝 a

theorem compact_tail {K : Set ℝ} (k : IsCompact K) {W : ℕ → ℝ → Prop}
    (h : ∀ a∈K, ∀ᶠ x in near a, W x.1 x.2) :
    ∀ᶠ j in atTop, ∀ a∈K, W j a := by
  have v : ∀ᶠ n : Index in 𝓝 ⊤, ∀ a∈K, ∀ j : ℕ, n≤j → W j a := by
    apply k.eventually_forall_of_forall_eventually
    intro a i
    obtain ⟨p,e,r,u,d⟩ := eventually_prod_iff.mp (h a i)
    obtain ⟨N,b⟩ := eventually_atTop.mp e
    have t : ∀ᶠ n : Index in 𝓝 ⊤, (N:Index)<n :=
      lt_mem_nhds (ENat.natCast_lt_top N)
    rw [nhds_prod_eq]
    filter_upwards [t.prod_mk u] with x y j l
    exact d (b j (by exact_mod_cast y.1.le.trans l)) y.2
  filter_upwards [ENat.tendsto_natCast_nhds_top.eventually v] with j e a i
  exact e a i j le_rfl

theorem localize {a : ℝ} {W : ℕ → ℝ → Prop}
    (h : ∀ᶠ x in near a, W x.1 x.2) :
    ∀ᶠ x in near a, ∀ᶠ t in 𝓝 x.2, W x.1 t := by
  obtain ⟨p,e,r,u,d⟩ := eventually_prod_iff.mp h
  filter_upwards [e.prod_mk u.eventually_nhds] with x y
  exact y.2.mono fun _ w => d y.1 w

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.compact_tail
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.localize

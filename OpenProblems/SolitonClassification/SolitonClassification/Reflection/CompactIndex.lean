import SolitonClassification.Limits.WindowRigidity
import Mathlib.Topology.Instances.ENat
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # A compact parameter containing all oscillation counts and the averaged limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

open scoped ENat

abbrev Index := ℕ∞
abbrev Interval := unitInterval
abbrev Domain := Index × Interval

theorem infinity_filter : 𝓝 (⊤ : Index)=pure ⊤ ⊔ map (fun n : ℕ => (n:Index)) atTop := by
  apply le_antisymm _ (sup_le (pure_le_nhds _) ENat.tendsto_natCast_nhds_top)
  intro s h
  have h₀ : (⊤:Index)∈s := (mem_sup.mp h).1
  have k : ∀ᶠ n : ℕ in atTop, (n:Index)∈s := (mem_sup.mp h).2
  obtain ⟨m,j⟩ := eventually_atTop.1 k
  have b := ENat.tendsto_nhds_top_iff_natCast_lt.mp
    (tendsto_id (x:=𝓝 (⊤:Index))) m
  filter_upwards [b] with n hn
  induction n using ENat.recTopCoe with
  | top => exact h₀
  | coe n =>
    apply j
    exact_mod_cast (show (m:Index)≤(n:Index) from hn.le)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_index {f : Index → X}
    (b : Tendsto (fun n : ℕ => f n) atTop (𝓝 (f ⊤))) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro n
  induction n using ENat.recTopCoe with
  | top =>
    rw [ContinuousAt,infinity_filter,tendsto_sup,tendsto_map'_iff]
    exact ⟨tendsto_pure_nhds f _,b⟩
  | coe n =>
    rw [ContinuousAt,ENat.nhds_natCast]
    exact tendsto_pure_nhds f _

theorem continuous_family {f : Index × X → Y}
    (a : ∀ n, Continuous (fun t => f (n,t)))
    (b : ∀ x, Tendsto (fun p : ℕ × X => f (p.1,p.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f (⊤,x)))) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨n,t⟩
  rw [ContinuousAt,nhds_prod_eq]
  induction n using ENat.recTopCoe with
  | top =>
    rw [infinity_filter,sup_prod,tendsto_sup,pure_prod,prod_map_left,tendsto_map'_iff,
      tendsto_map'_iff]
    exact ⟨(a _).tendsto _,b t⟩
  | coe n =>
    rw [ENat.nhds_natCast,pure_prod,tendsto_map'_iff]
    exact (a _).tendsto _

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.infinity_filter
#print axioms ClosedSimilarity.Limits.Selected.Family.continuous_index
#print axioms ClosedSimilarity.Limits.Selected.Family.continuous_family

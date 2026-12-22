import Migration.Carrier.Macro.GraphInverse

/-! # Continuous averaging weights on a finite metric cover -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {X E : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem hats {δ : ℝ} (p : 0 < δ) :
    ∃ (s : Finset X) (w : X → C(X,ℝ)), (∀ i t, 0 ≤ w i t) ∧
      (∀ t, ∑ i ∈ s, w i t = 1) ∧ (∀ i t, 0 < w i t → dist t i < δ) := by
  classical
  obtain ⟨u,_,q,h⟩ := (isCompact_univ (X:=X)).finite_cover_balls p
  let s := q.toFinset
  let v := fun i t : X => max 0 (δ-dist t i)
  let V := fun t => ∑ i ∈ s, v i t
  have nn (i t) : 0 ≤ v i t := le_max_left ..
  have nz (t) : 0 < V t := by
    obtain ⟨i,b,d⟩ := mem_iUnion₂.mp (h (mem_univ t))
    refine Finset.sum_pos' (fun i _ => nn i t) ⟨i,q.mem_toFinset.mpr b,?_⟩
    exact lt_of_lt_of_le (sub_pos.mpr (Metric.mem_ball.mp d)) (le_max_right ..)
  have c (i) : Continuous (v i) := by unfold v; fun_prop
  have y : Continuous V := continuous_finsetSum _ fun i _ => c i
  let w := fun i => (⟨fun t => v i t/V t,(c i).div y fun t => (nz t).ne'⟩ : C(X,ℝ))
  refine ⟨s,w,fun i t => div_nonneg (nn i t) (nz t).le,fun t => ?_,fun i t r => ?_⟩
  · change ∑ i ∈ s, v i t/V t = 1
    rw [← Finset.sum_div]
    exact div_self (nz t).ne'
  by_contra! z
  have e : v i t = 0 := max_eq_left (sub_nonpos.mpr z)
  change 0 < v i t/V t at r
  rw [e,zero_div] at r
  exact lt_irrefl _ r

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.hats

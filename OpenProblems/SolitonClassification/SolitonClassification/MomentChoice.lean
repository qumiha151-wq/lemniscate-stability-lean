import SolitonClassification.MomentOrdering
import SolitonClassification.MomentCompare

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable (m : Marked)

theorem general_row {F : ℚ → Row} {f : ℝ → ℝ} (cf : Continuous f)
    (ef : ∀ q, value m.coordinates (F q) = f (q*m.curve.period)) :
    Meets m (Set.range F) ↔ ∀ t, 0≤f t := by
  rw [←sample_test m.curve.period_pos cf]
  constructor
  · intro h q
    rw [←ef]
    exact h _ (Set.mem_range_self q)
  · rintro h p ⟨q,rfl⟩
    rw [ef]
    exact h q

theorem local_order {F G : ℚ → Row} {f g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f m.curve.period) (pg : Function.Periodic g m.curve.period)
    (hf : ∀ s, 0≤f s)
    (ef : ∀ q, value m.coordinates (F q) = f (q*m.curve.period))
    (eg : ∀ q, value m.coordinates (G q) = g (q*m.curve.period)) :
    (∀ n, ∃ j, Meets m (Set.range (prefer n j F G))) ↔ (∀ t, f t=0 → 0≤g t) := by
  rw [order_test m.curve.period_pos cf cg pf pg hf]
  refine forall_congr' fun n => exists_congr fun j => ?_
  apply general_row m (f:=fun t => (j:ℝ)*f t+g t+1/((n:ℝ)+1)) (by fun_prop)
  intro q
  simp only [prefer,margin,map_add,value_mul,value_C,ef,eg,Rat.cast_natCast,Rat.cast_div,
    Rat.cast_add,Rat.cast_one]

theorem kDiff_continuous : Continuous m.kDiff := continuous_const.sub m.curve.continuous_k
theorem uDiff_continuous : Continuous m.uDiff := continuous_const.sub m.along_cont
theorem wDiff_continuous : Continuous m.wDiff := continuous_const.sub m.across_cont

theorem sample_top : m.TopAt 0 ↔
    Meets m (Set.range lead) ∧
    (∀ n, ∃ j, Meets m (Set.range (prefer n j tie₁ second))) ∧
    (∀ n, ∃ j, Meets m (Set.range (prefer n j tie₂ third))) := by
  rw [m.top_iff,m.general_row m.kDiff_continuous m.lead_value,
    m.local_order (f:=m.zero₁) (m.kDiff_continuous.pow 2) m.uDiff_continuous
      (fun t => by simp only [zero₁,kDiff,m.curve.periodic_k t])
      (fun t => by simp only [uDiff,m.along_period t]) (fun t => sq_nonneg _)
      m.tie₁_value m.second_value,
    m.local_order (f:=m.zero₂) ((m.kDiff_continuous.pow 2).add (m.uDiff_continuous.pow 2))
      m.wDiff_continuous
      (fun t => by simp only [zero₂,kDiff,uDiff,m.curve.periodic_k t,m.along_period t])
      (fun t => by simp only [wDiff,m.across_period t])
      (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))
      m.tie₂_value m.third_value]

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.sample_top

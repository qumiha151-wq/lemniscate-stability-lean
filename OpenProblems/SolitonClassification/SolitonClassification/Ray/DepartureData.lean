import SolitonClassification.Ray.OpenCompactness

/-! # The limiting data and a strictly positive right interval at vanishing stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Departure (z : ℕ → Motion) (Y W : ℝ → ℂ) : Prop where
  conv : Convergence z Y W
  unit : ‖Y 0‖ = 1
  zero : W 0 = 0
  start : ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ioc 0 b, 0 < ‖W t‖

namespace Run
variable {L q c : ℝ} {z : ℕ → Run L q c} {Y W : ℝ → ℂ}

theorem base_limit (r : Tendsto (fun n => (z n).R) atTop atTop) :
    Tendsto (fun n => (z n).motion.Y 0 - unitDir (z n).β) atTop (𝓝 0) ∧
    Tendsto (fun n => (z n).motion.W 0) atTop (𝓝 0) :=
  ⟨squeeze_zero_norm (fun n => (z n).baseY)
    (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp r).const_div_atTop _),
    squeeze_zero_norm (fun n => (z n).baseW)
    (((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp r).const_div_atTop _)⟩

theorem departure (r : Tendsto (fun n => (z n).R) atTop atTop)
    (v : Convergence (fun n => (z n).motion) Y W) : Departure (fun n => (z n).motion) Y W := by
  obtain ⟨a,b⟩ := base_limit r
  have k := (z 0).passage.width.pos
  refine ⟨v,?_,tendsto_nhds_unique (v.value 0) b,c/4,by positivity,?_⟩
  · have y := ((v.point 0).sub a).norm
    simp only [sub_sub_cancel,sub_zero,unit_norm] at y
    exact tendsto_nhds_unique y tendsto_const_nhds
  · intro t ht
    exact (mul_pos (div_pos k (by norm_num)) ht.1).trans_le
      (ge_of_tendsto (v.value t).norm
        (Eventually.of_forall (fun n => (z n).lower ⟨ht.1.le,ht.2⟩)))

theorem compact (r : Tendsto (fun n => (z n).R) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W, Departure (fun n => (z (φ n)).motion) Y W := by
  obtain ⟨φ,i,Y,W,d⟩ := origin_compact (fun n => (z n).origin)
    ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp r)
  exact ⟨φ,i,Y,W,departure (z := z ∘ φ) (r.comp i.tendsto_atTop) d⟩

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.departure
#print axioms ClosedSimilarity.Limits.Ray.Run.compact

import SolitonClassification.Gap.AngularClock

/-! # A scale-invariant small-stress criterion using no degenerating-sequence hypothesis. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential

def product (p : Circuit) := p.H^2*p.minimumStress^3

theorem floor_range (p : Circuit) : 0≤p.minimumStress ∧ floor p≤1 := by
  obtain ⟨t,_,e,_⟩ := p.least_stress
  unfold floor
  rw [←e]
  refine ⟨?_,by simpa only [sqrt_one] using sqrt_le_sqrt (Physical.ceiling p t)⟩
  rw [←Orbit.root_sq]
  exact sq_nonneg _

theorem product_pos {p : Circuit} (i : 0<product p) : 0<floor p := by
  apply sqrt_pos.mpr
  by_contra! a
  rw [product,le_antisymm a (floor_range p).1] at i
  simp at i

theorem inverse_product {p : Circuit} (i : 0<floor p) :
    separation p^2=(product p)⁻¹ := by
  rw [product,←floor_sq i,separation,div_pow,inv_pow,←pow_mul,←pow_mul,mul_inv,
    div_eq_mul_inv,mul_comm (3:ℕ)]

variable {p : ℕ → Circuit}

theorem separation_limit (i : ∀ n, 0<product (p n))
    (h : Tendsto (fun n => product (p n)) atTop atTop) :
    Tendsto (fun n => separation (p n)) atTop (𝓝 0) := by
  have e := h.inv_tendsto_atTop.sqrt
  rw [sqrt_zero] at e
  apply e.congr
  intro n
  have v := product_pos (i n)
  rw [Pi.inv_apply,←inverse_product v,sqrt_sq]
  exact (div_pos (inv_pos.mpr (p n).Hp) (pow_pos v _)).le

theorem pitch_limit (i : ∀ n, 0<floor (p n))
    (h : Tendsto (fun n => separation (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => |(p n).b|/floor (p n)) atTop (𝓝 0) := by
  have w := (h.pow 2).const_mul Decay.K
  norm_num at w
  apply tendsto_order.2
  constructor
  · intro x a
    exact Eventually.of_forall fun n => a.trans_le (div_nonneg (abs_nonneg _) (i _).le)
  · intro x a
    filter_upwards [w.eventually (gt_mem_nhds (pow_pos a 6))] with n v
    by_contra! e
    exact (not_lt_of_ge ((pow_le_pow_left₀ a.le e 6).trans (normalized_pitch _ (i n)))) v

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.inverse_product
#print axioms ClosedSimilarity.Limits.Selected.Gap.separation_limit
#print axioms ClosedSimilarity.Limits.Selected.Gap.pitch_limit

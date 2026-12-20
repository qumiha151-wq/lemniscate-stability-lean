import SolitonClassification.Ray.ScaledOutbound

/-! # Uniform convergence along arbitrary families with converging middle bearings -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem outgoing_limit {ι : Type*} {l : Filter ι} {x : ι → Shot} {R : ι → ℝ} {β : ℝ}
    (r : Tendsto R l atTop)
    (u : ∀ᶠ i in l, Near (x i) (L^3) m ∧ Strip (x i) L (R i) q)
    (p : Tendsto (fun i => (x i).bearing (R i)) l (𝓝 β)) :
    TendstoUniformlyOn (fun i => (x i).path (R i)) (fun t : ℝ => (t:ℂ)*unitDir β) l (Icc 0 1) ∧
    TendstoUniformlyOn (fun i => (x i).force (R i)) (fun _ => 0) l (Icc 0 1) := by
  have a := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp r).const_div_atTop (trackCost L)
  have d := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp r).const_div_atTop 2
  have c : Tendsto (fun i => trackCost L/(R i)^3 + |(x i).bearing (R i) - β|) l (𝓝 0) := by
    simpa using a.add (p.sub_const β).abs
  have s := r.eventually (eventually_ge_atTop (2*L))
  constructor <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro ε e
  · filter_upwards [u,s,c.eventually (gt_mem_nhds e)] with i k t v
    intro y j
    have w := (b.outbound k.1 k.2 t j).1
    rw [dist_comm,dist_eq_norm]
    apply lt_of_le_of_lt _ v
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((y:ℂ)*unitDir ((x i).bearing (R i))) _).trans
    apply add_le_add w
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg j.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) j.2).trans (unit_dist _ _)
  · filter_upwards [u,s,d.eventually (gt_mem_nhds e)] with i k t v
    intro y j
    rw [dist_zero_left]
    exact (b.outbound k.1 k.2 t j).2.trans_lt v

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.outgoing_limit

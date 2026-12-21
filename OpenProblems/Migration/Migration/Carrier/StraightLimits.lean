import Migration.Carrier.CellStraightening

/-! # Uniform convergence to a straight tangent and the full set of limit laws -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {D P t : ℝ}

theorem History.limits (h : History U P) (a : Inside U P) :
    Tendsto (fun t => (U t).energy) atTop (𝓝 0) ∧
    Tendsto (fun t => (U t).span) atTop (𝓝 0) ∧
    Tendsto (fun t => (U t).len) atTop (𝓝 P) ∧
    TendstoUniformly (fun t => (U t).tangent) (fun _ => (1:ℂ)) atTop := by
  obtain ⟨D,_,_,j⟩ := h.geometry a
  let L := P / cos (D/2)
  have v := h.energy_limit a
  have w (b : ℝ) : Tendsto (fun t => (U t).energy * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using v.mul (tendsto_const_nhds (x := b))
  refine ⟨v,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_,
    Metric.tendstoUniformly_iff.mpr ?_⟩
  · intro ε p
    filter_upwards [eventually_ge_atTop 0,(w L).eventually (gt_mem_nhds
      (show 0 < ε^2 by positivity))] with t r u
    have k : (U t).span^2 ≤ (U t).energy * L/2 := (j t r).2.2.2.2.1
    rw [Real.dist_eq,sub_zero]
    exact (sq_lt_sq.mp (by linarith [sq_pos_of_pos p] : (U t).span^2 < ε^2)).trans_eq
      (abs_of_pos p)
  · intro ε p
    filter_upwards [eventually_ge_atTop 0,(w (L^2)).eventually (gt_mem_nhds p)] with t r u
    have k : (U t).len - P ≤ (U t).energy * L^2/16 := (j t r).2.2.2.2.2.1
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (j t r).2.1)]
    linarith
  intro ε p
  have y := mul_pos h.path.pos (sq_pos_of_pos p)
  filter_upwards [eventually_ge_atTop 0,(w (L^2)).eventually (gt_mem_nhds y)] with t r u s
  have k : P * ‖(U t).tangent s - 1‖^2 ≤ (U t).energy * L^2/2 :=
    (j t r).2.2.2.2.2.2 s
  rw [dist_comm,dist_eq_norm]
  have m : ‖(U t).tangent s - 1‖^2 < ε^2 := lt_of_mul_lt_mul_left (by linarith) h.path.pos.le
  exact (le_abs_self _).trans_lt ((sq_lt_sq.mp m).trans_eq (abs_of_pos p))

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.History.limits

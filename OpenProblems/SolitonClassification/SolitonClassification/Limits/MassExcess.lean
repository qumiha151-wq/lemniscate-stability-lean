import SolitonClassification.Limits.ReturnMoments

/-! # Separating the marked traversal from all secondary contributions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem split_period {L : ℝ} (g : ClosedTrace Y W L)
    {f : ℝ → ℝ} (h : Continuous f) :
    (∫ x in (0:ℝ)..L, f ‖W x‖) =
      (∫ x in leftEnd W 0..rightEnd W 0, f ‖W x‖) +
      (∫ x in halfTime..(-halfTime+L), f ‖W x‖) := by
  have w : Function.Periodic (fun x => f ‖W x‖) L := g.wp.comp (fun z => f ‖z‖)
  have k : Continuous (fun x => f ‖W x‖) := h.comp a.wc.norm
  rw [a.central_cut.1,a.central_cut.2,intervalIntegral.integral_add_adjacent_intervals
    (k.intervalIntegrable _ _) (k.intervalIntegrable _ _),w.intervalIntegral_add_eq _ 0,zero_add]

theorem secondary_cost {L : ℝ} (g : ClosedTrace Y W L) :
    mass W L=minEnergy*(1+radiiMoment Y W halfTime (-halfTime+L) 3) ∧
    (∫ x in (0:ℝ)..L, radius W x) =
      π/(2*omega0)*(1+radiiMoment Y W halfTime (-halfTime+L) 2) := by
  obtain ⟨l,p,q,_⟩ := a.return_data g
  have m := a.moments l.le p q
  have b : radius W 0=1 := by rw [radius,a.peak,Real.sqrt_one]
  constructor
  · have e := a.split_period g (f:=fun x => γ*x) (continuous_const.mul continuous_id)
    rw [a.bending a.center,b,one_pow,m.energy] at e
    rw [mass,e];ring
  have d := a.split_period g (f:=Real.sqrt) Real.continuous_sqrt
  change (∫ x in (0:ℝ)..L, radius W x) = (∫ x in leftEnd W 0..rightEnd W 0, radius W x)
      + (∫ x in halfTime..(-halfTime+L), radius W x) at d
  rw [d,a.phase_arc a.center,b,one_pow,m.phase];ring

theorem cubic {L : ℝ} (g : ClosedTrace Y W L) :
    minEnergy ≤ mass W L ∧ mass W L ≤ minEnergy*(1+allowance L^3) ∧
    (∫ x in (0:ℝ)..L, radius W x) ≤ π/(2*omega0)*(1+allowance L^2) := by
  rw [(a.secondary_cost g).1,(a.secondary_cost g).2]
  refine ⟨le_mul_of_one_le_right minEnergy_pos.le (le_add_of_nonneg_right ?_),
    mul_le_mul_of_nonneg_left (add_le_add_right (a.return_moments g 2) _) minEnergy_pos.le,
    mul_le_mul_of_nonneg_left (add_le_add_right (a.return_moments g 1) _)
      (by have := omega0_pos;positivity)⟩
  exact tsum_nonneg fun c => (pow_pos (radius_pos c.2.2.2) _).le

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.secondary_cost
#print axioms ClosedSimilarity.Limits.Chain.cubic

import OneTurnFlow.MaterialCenter

/-! # Comparison with the reciprocal energy -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


def turn (c : ForwardImmersion) := arcTurn (c.position 0) 0 c.period

variable (c : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) {t : ℝ}

theorem excess_eq (ht : 0 ≤ t) :
    excess (c.regularPositionAt ht).closedFrenetCurve (turn c)=c.multicoverOscillation t := by
  rw [excess,PeriodicRegularPosition.closedFrenetCurve_energy,
    PeriodicRegularPosition.closedFrenetCurve_period,multicoverOscillation,
    initialAbsoluteTurning,sq_abs,normalizedProduct,←mul_assoc]
  rfl

theorem drift_algebra {L E D V x : ℝ} (lp : 0<L) (ep : 0<E) (dn : 0≤D) (vn : 0≤V)
    (a : x^2*L ≤ 4*V*D) (b : E^2 ≤ D*L^3) :
    |x| ≤ (2*√V*(E*L))*(D/E^2) := by
  have j := mul_le_mul a b (sq_nonneg E) (by positivity)
  have u : |x| * E ≤ 2*√V*L*D := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ lp
    rw [mul_pow,sq_abs,mul_pow,mul_pow,mul_pow,sq_sqrt vn]
    linarith only [j]
  apply le_of_mul_le_mul_right _ ep
  apply u.trans
  exact le_of_eq (by field_simp)

theorem drift_bound (hf : c.IsNormalFEF) (lc : ∀ z,|l z| ≤ ‖z‖) (ht : 0<t) :
    |deriv (meanCoord l c) t| ≤
    (2*√(c.multicoverOscillation t)*c.normalizedProduct t)*(c.dissipation t/c.energy t^2) := by
  let p := (c.regularPositionAt ht.le).closedFrenetCurve
  have h : (∫ x in (0:ℝ)..p.period,p.curvature x)=turn c := c.nash_closed_turn_at hf ht.le
  have nn := excess_nn p h
  have a := drift_sq p l lc h
  have w : excess p (turn c)=c.multicoverOscillation t := excess_eq c ht.le
  rw [w] at nn a
  rw [show p.dissipation=c.dissipation t from
    (c.regularPositionAt ht.le).closedFrenetCurve_dissipation] at a
  rw [(mean_d l c hf ht).deriv]
  apply drift_algebra (c.length_pos ht.le) (c.energy_pos ht.le) (c.dissipation_nonneg t) nn a
  exact (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.pi_gt_three])).trans
    (c.sharp_virial ht.le)

theorem inverse_d (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (fun s => (c.energy s)⁻¹) (c.dissipation t/c.energy t^2) t := by
  have a := (c.energy_hasDerivAt_normal hf ht).inv (c.energy_pos ht.le).ne'
  rw [neg_neg] at a
  exact a

theorem scale_dominates (ht : 0≤t) : (c.energy t)⁻¹ ≤ c.length t := by
  rw [inv_le_iff_one_le_mul₀ (c.energy_pos ht),mul_comm]
  exact (show 1 ≤ 2*π^2 by nlinarith [Real.pi_gt_three]).trans (c.sharp_energy_length ht)

end OneTurnFlow

#print axioms OneTurnFlow.drift_bound

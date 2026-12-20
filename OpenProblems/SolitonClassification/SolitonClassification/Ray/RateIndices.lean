import SolitonClassification.Ray.AccumulatedClock

/-! # An explicit remainder for four oscillator indices per period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def rateCost (q : ℝ) := 4*(1 + startGap + clockCost q*rightTime)

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem initial_gap : |p.clockGap 0| ≤ startGap := by
  have a := p.z.seed_error
  have b := p.z.pos
  rw [Run.phaseScale,abs_div,abs_of_pos (by positivity : 0 < p.z.R^6),
    div_le_div_iff_of_pos_right (by positivity : 0 < p.z.R^6)] at a
  simpa only [startGap,clockGap,intervalIntegral.integral_same,zero_div,mul_zero,sub_zero]
    using a.trans (le_abs_self _)

theorem endpoint_gap :
    |(p.n:ℝ)*cycle - (∫ s in p.z.R^3..p.half, p.rate s)/2| ≤
      (startGap+clockCost q*rightTime)*p.z.R^4 := by
  have a := abs_add_le (p.clockGap p.t-p.clockGap 0) (p.clockGap 0)
  rw [sub_add_cancel] at a
  rw [← show p.clockGap p.t =
      (p.n:ℝ)*cycle - (∫ s in p.z.R^3..p.half, p.rate s)/2 by
        rw [clockGap,p.cycle_eq,p.return_integral];ring]
  have j := le_mul_of_one_le_right (show 0 ≤ startGap from abs_nonneg _)
    (one_le_pow₀ (n:=4) p.z.passage.one)
  linarith only [a,p.initial_gap,p.clock_control,j]

theorem four_waves (v : initialCost L ≤ p.z.R) :
    |p.profile.arcFrequency 0 p.profile.length * p.profile.H * cycle -
      4*(p.n:ℝ)*cycle| ≤ rateCost q*p.z.R^4 := by
  rw [p.double_rate,← intervalIntegral.integral_add_adjacent_intervals
    (p.rate_c.intervalIntegrable 0 (p.z.R^3)) (p.rate_c.intervalIntegrable _ p.half)]
  have j := abs_le.mp (p.radial_integral v)
  have b := abs_le.mp p.endpoint_gap
  unfold rateCost
  exact abs_le.mpr ⟨by linarith only [j.1,b.2],by linarith only [j.2,b.1]⟩

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.four_waves

import SolitonClassification.ZeroTurnAngleFloor
import SolitonClassification.NashOneTurnRigidity

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem nash_below_pi_fourth_turning
    (below : 2*c.energy*c.period<Real.pi^4) :
    (∫ s in 0..c.period,c.curvature s)=2*Real.pi ∨
      (∫ s in 0..c.period,c.curvature s)= -(2*Real.pi) := by
  obtain ⟨n,h⟩ := c.curvature_turns_integer
  have cs := ClosedSimilarity.LowBending.interval_integral_mul_sq_le (f:=fun _ : ℝ => (1:ℝ))
    continuous_const c.curvature_continuous c.period_pos.le
  have cc : (∫ s in 0..c.period,c.curvature s)^2≤2*c.energy*c.period := by
    unfold energy
    have bound : (∫ s in 0..c.period,c.curvature s)^2≤c.period*(∫ s in 0..c.period,c.curvature s^2) := by
      simpa using cs
    linarith only [bound]
  have pgt : Real.pi^2<16 := by
    nlinarith only [mul_pos (sub_pos.mpr Real.pi_lt_four) (show 0<4+Real.pi by positivity)]
  have p4 : Real.pi^4<16*Real.pi^2 := by
    nlinarith only [mul_lt_mul_of_pos_right pgt (sq_pos_of_pos Real.pi_pos)]
  have nz : n≠0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_mul] at h
    linarith only [c.zero_turn_pi_fourth h,below]
  rw [h] at cc
  have small : (n:ℝ)^2<4 := by
    by_contra! large
    nlinarith only [cc,below,mul_le_mul_of_nonneg_right large (sq_nonneg (2*Real.pi)),p4]
  have nsq : n^2<4 := by exact_mod_cast small
  have vals : n=1 ∨ n= -1 := by
    have hi : n<2 := by nlinarith only [nsq,sq_nonneg (n-2)]
    have lo : -2<n := by nlinarith only [nsq,sq_nonneg (n+2)]
    omega
  rcases vals with rfl|rfl
  · left; simpa using h
  · right; simpa using h

end ClosedSimilarity.LowBending.ClosedFrenetCurve

namespace ClosedSimilarity.ClosedUnitFrenetCurve

/-- On all closed native profiles normalized bending strictly below π⁴ forces a
once-covered circle. Both signs of the turning and zero turning are handled. -/
theorem nash_below_pi_fourth_rigidity (c : ClosedUnitFrenetCurve) (a b : ℝ)
    (shape : ∀s,c.force s= -a*c.normalSupport s-b*c.tangentSupport s)
    (cap : c.period*(∫s in 0..c.period,c.k s^2)<Real.pi^4) :
    ∃K:ℝ,(K*c.period=2*Real.pi ∨ K*c.period= -(2*Real.pi)) ∧ ∀s,c.k s=K := by
  refine c.nash_one_turn_similarity_rigidity a b ?_ shape ?_
  · apply c.lowBendingCurve.nash_below_pi_fourth_turning
    change 2*((∫s in 0..c.period,c.k s^2)/2)*c.period<Real.pi^4
    linarith only [cap]
  · have pi2 : Real.pi^2<(57069/5000:ℝ) := by
      nlinarith only [mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0<3.15+Real.pi by positivity)]
    nlinarith only [cap,mul_le_mul_of_nonneg_right pi2.le (sq_nonneg Real.pi)]

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.nash_below_pi_fourth_rigidity

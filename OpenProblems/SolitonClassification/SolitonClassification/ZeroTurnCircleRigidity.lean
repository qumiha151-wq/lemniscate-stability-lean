import SolitonClassification.ZeroTurnCalibration
import SolitonClassification.HalfAngleSubstitution
import SolitonClassification.ZeroTurnEllipticIntegral
import SolitonClassification.NashCircleGenerators

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

private theorem large_turn_energy : (112:ℝ)<16*Real.pi^2 := by
  nlinarith only [mul_pos (sub_pos.mpr Real.pi_gt_three) (show 0<Real.pi+3 by positivity)]

/-- Every zero-turn closed arclength curve has normalized bending strictly above 112. -/
theorem zero_turn_bending_gt_112 (c : ClosedFrenetCurve)
    (zero : (∫s in 0..c.period,c.curvature s)=0) :
    112<2*c.energy*c.period := by
  rcases c.zero_turn_calibration zero with large|⟨a,ha,hπ,cut⟩
  · exact large_turn_energy.trans_le large
  have ap : 0<a := by linarith [Real.pi_pos]
  let m := Real.sin (a/2)^2
  have ca : Real.cos a=1-2*m := by
    have eq := Real.cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at eq
    dsimp only [m]
    nlinarith only [eq,Real.sin_sq_add_cos_sq (a/2)]
  have cn := Real.cos_neg_of_pi_div_two_lt_of_lt ha (by linarith [Real.pi_pos])
  have hm : 1/2<m := by linarith only [cn,ca]
  have h1 : m<1 := by
    have cp := Real.cos_pos_of_mem_Ioo (x:=a/2) ⟨by linarith [Real.pi_pos],by linarith⟩
    dsimp only [m]
    nlinarith only [sq_pos_of_pos cp,Real.sin_sq_add_cos_sq (a/2)]
  have bound := ZeroTurnScalar.ellipticIntegral_strict hm h1
  have arc : zeroTurnAction a=(2*Real.sqrt 2*m)*ZeroTurnScalar.ellipticIntegral m :=
    ClosedSimilarity.ZeroTurnCalibration.half_angle_substitution ap hπ
  have sqr : 16*(zeroTurnAction a)^2=128*(m*ZeroTurnScalar.ellipticIntegral m)^2 := by
    rw [arc]
    ring_nf
    norm_num
    ring
  rw [sqr,ca] at cut
  apply lt_of_mul_lt_mul_right (a:=2*m-1) _ (by linarith : 0≤2*m-1)
  nlinarith only [bound,cut]

/-- The energy cap controls the turning number before any similarity equation is imposed. -/
theorem bending_at_most_112_turning (c : ClosedFrenetCurve)
    (cap : 2*c.energy*c.period≤112) :
    (∫s in 0..c.period,c.curvature s)=2*Real.pi ∨
      (∫s in 0..c.period,c.curvature s)= -(2*Real.pi) := by
  obtain ⟨n,h⟩ := c.curvature_turns_integer
  have cs := interval_integral_mul_sq_le (f:=fun _ : ℝ => (1:ℝ)) continuous_const
    c.curvature_continuous c.period_pos.le
  have cc : (∫s in 0..c.period,c.curvature s)^2≤2*c.energy*c.period := by
    unfold energy
    have bound : (∫s in 0..c.period,c.curvature s)^2≤c.period*(∫s in 0..c.period,c.curvature s^2) := by
      simpa using cs
    linarith only [bound]
  have nz : n≠0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_mul] at h
    exact (c.zero_turn_bending_gt_112 h).not_ge cap
  rw [h] at cc
  have small : (n:ℝ)^2<4 := by
    by_contra! large
    nlinarith only [cc,cap,mul_le_mul_of_nonneg_right large (sq_nonneg (2*Real.pi)),large_turn_energy]
  have nsq : n^2<4 := by exact_mod_cast small
  have hi : n<2 := by nlinarith only [nsq,sq_nonneg (n-2)]
  have lo : -2<n := by nlinarith only [nsq,sq_nonneg (n+2)]
  have choices : n=1 ∨ n= -1 := by omega
  rcases choices with rfl|rfl
  · left; simpa using h
  · right; simpa using h

end ClosedSimilarity.LowBending.ClosedFrenetCurve

namespace ClosedSimilarity.ClosedUnitFrenetCurve

/-- A closed free-elastic similarity profile of normalized bending at most 112
is a once-covered circle in its original coordinates, for every similarity generator. -/
theorem bending_at_most_112_circle (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s)
    (cap : c.period*(∫s in 0..c.period,c.k s^2)≤112) :
    ∃ (K : ℝ) (O A : ℂ), (K*c.period=2*Real.pi ∨ K*c.period= -(2*Real.pi)) ∧
      A≠0 ∧ ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*Complex.I=O+A*Complex.exp (((K*s:ℝ):ℂ)*Complex.I) := by
  apply c.nash_all_similarity_generators a b vx vy law
  right
  constructor
  · apply c.lowBendingCurve.bending_at_most_112_turning
    change 2*((∫s in 0..c.period,c.k s^2)/2)*c.period≤112
    linarith only [cap]
  · have p := Real.pi_gt_d2
    nlinarith only [cap,mul_pos (sub_pos.mpr p) (show 0<Real.pi+3.14 by positivity)]

end ClosedSimilarity.ClosedUnitFrenetCurve

#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.zero_turn_bending_gt_112
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.bending_at_most_112_turning
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.bending_at_most_112_circle

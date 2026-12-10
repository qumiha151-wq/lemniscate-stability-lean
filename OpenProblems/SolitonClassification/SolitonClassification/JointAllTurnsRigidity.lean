import SolitonClassification.ZeroTurnAngleFloor
import SolitonClassification.JointOneTurnRigidity

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem joint_low_product_turning
    (below : 2*c.energy*c.period≤4*Real.pi^2+47) :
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
  have pgt : 9<Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have nz : n≠0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_mul] at h
    have p2 : (981/100:ℝ)<Real.pi^2 := by nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-314/100)]
    nlinarith only [c.zero_turn_pi_fourth h,below,p2,sq_nonneg (Real.pi^2-981/100)]
  rw [h] at cc
  have small : (n:ℝ)^2<4 := by
    by_contra! large
    nlinarith only [cc,below,mul_le_mul_of_nonneg_right large (sq_nonneg (2*Real.pi)),pgt]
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

/-- On all closed native profiles the geometric defect-47 cap alone forces a
once-covered circle. Both signs of the turning and zero turning are handled. -/
theorem joint_low_bending_similarity_rigidity (c : ClosedUnitFrenetCurve) (a b : ℝ)
    (shape : ∀s,c.force s= -a*c.normalSupport s-b*c.tangentSupport s)
    (cap : c.period*(∫s in 0..c.period,c.k s^2)≤4*Real.pi^2+47) :
    ∃K:ℝ,(K*c.period=2*Real.pi ∨ K*c.period= -(2*Real.pi)) ∧ ∀s,c.k s=K := by
  apply c.joint_one_turn_similarity_rigidity a b _ shape cap
  apply c.lowBendingCurve.joint_low_product_turning
  change 2*((∫s in 0..c.period,c.k s^2)/2)*c.period≤4*Real.pi^2+47
  linarith only [cap]

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.joint_low_bending_similarity_rigidity

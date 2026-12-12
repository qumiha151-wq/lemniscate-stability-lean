import LengthGrowth.ActualFlow.LoopMain

/-! The same position functional in a fixed [0,1] coordinate. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Real

def fixedAngle (L : ℝ) (k : ℝ → ℝ) (z : ℝ) : ℝ := -phase L k (L*z)

theorem fixed_projection (L : ℝ) (k : ℝ → ℝ) :
    L * (∫ z in (0:ℝ)..1, cos (fixedAngle L k z)) = position L k := by
  simp only [fixedAngle,cos_neg]
  simpa only [smul_eq_mul,mul_zero,mul_one,position] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
      (fun x => cos (phase L k x)) L)

theorem fixed_angle_end (L : ℝ) (k : ℝ → ℝ) : fixedAngle L k 1 = 0 := by
  simp [fixedAngle,phase]

theorem fixed_cont {L : ℝ} (hL : 1 ≤ L) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 L) :
    ContinuousOn (fixedAngle L k) (uIcc 0 1) := by
  have h := zero_le_one.trans hL
  have hm : ContinuousOn (fun z => L*z) (uIcc 0 1) :=
    (continuous_const.mul continuous_id).continuousOn
  refine (phase_continuous hk).neg.comp hm ?_
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  rw [uIcc_of_le h]
  exact ⟨mul_nonneg h hz.1,mul_le_of_le_one_right h hz.2⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.fixed_projection
#print axioms LengthGrowth.RotatingFront.Rows.Join.fixed_cont

import SolitonClassification.Ray.InwardWave

/-! # Divergent peak stress and the exact normalized length of the diameter family -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def diameterLength := 2*√(3*γ)*(1 + 1/γ)

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem radius_cubed : Tendsto (fun n => (f.p n).z.R^3) atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp f.scale

theorem amplitude : Tendsto (fun n => (f.p n).profile.A/(f.p n).z.R^3)
    atTop (𝓝 (1/√(3*γ))) := by
  have b := f.peak_ratio.sqrt
  rw [topHeight,Real.sqrt_div zero_le_one,Real.sqrt_one] at b
  apply b.congr
  intro n
  have p := (f.p n).z.pos
  rw [Real.sqrt_div (f.p n).profile.Hp.le,← (f.p n).profile.A_sq,
    Real.sqrt_sq (f.p n).profile.Ap.le,show (f.p n).z.R^6 = ((f.p n).z.R^3)^2 by ring,
    Real.sqrt_sq (by positivity)]

theorem large_A : Tendsto (fun n => (f.p n).profile.A) atTop atTop := by
  have h := γ_pos
  refine (f.radius_cubed.atTop_mul_pos (by positivity) f.amplitude).congr ?_
  intro n
  exact mul_div_cancel₀ _ (pow_ne_zero _ (f.p n).z.pos.ne')

theorem large_H : Tendsto (fun n => (f.p n).profile.H) atTop atTop := by
  apply ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp f.large_A).congr
  exact fun n => (f.p n).profile.A_sq

theorem travel_time : Tendsto (fun n => (f.p n).length/(f.p n).z.R^3)
    atTop (𝓝 (2*(1+center))) := by
  apply ((f.terminal.const_add 1).const_mul 2).congr
  intro n
  have := (f.p n).z.pos
  unfold Trip.length Trip.half Run.time
  field_simp

theorem length_limit : Tendsto (fun n => (f.p n).profile.length) atTop (𝓝 diameterLength) := by
  have h := γ_pos
  have u := f.travel_time.div f.amplitude (by positivity)
  rw [show 2*(1+center)/(1/√(3*γ)) = diameterLength by
    unfold center diameterLength
    field_simp] at u
  apply u.congr
  intro n
  change _ = (f.p n).length / (f.p n).profile.A
  exact div_div_div_cancel_right₀ (pow_ne_zero 3 (f.p n).z.pos.ne') _ _

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.large_H
#print axioms ClosedSimilarity.Limits.Ray.Series.length_limit

import RadialCentroid.TransverseMoment

/-! # Change from the shooting scale to the cube root of amplitude -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

def diameterFactor := √(3*γ)

def signedDrift := diameterFactor ^ (1/3 : ℝ) * incomingConstant

def coefficient := π * diameterFactor * |signedDrift| / (2*omega0*diameterLength)

theorem factor_pos : 0 < diameterFactor := by
  have := γ_pos
  unfold diameterFactor
  positivity

theorem coefficient_eq :
    coefficient = meanConstant * diameterFactor ^ (1/3 : ℝ) := by
  have h := factor_pos
  have e : signedDrift < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith [incoming_bound])
  rw [coefficient,abs_of_neg e,signedDrift,meanConstant,center]
  change π * diameterFactor * -(diameterFactor ^ (1/3 : ℝ) * incomingConstant) /
    (2*omega0*(2*diameterFactor*(1+1/γ))) = _
  have w := omega0_pos
  have g := γ_pos
  field_simp
  ring

theorem coefficient_pos : 0 < coefficient := by
  rw [coefficient_eq]
  exact mul_pos meanConstant_pos (Real.rpow_pos_of_pos factor_pos _)

theorem root_ratio :
    Tendsto (fun n => (f.p n).z.R / (f.p n).profile.A ^ (1/3 : ℝ)) atTop
      (𝓝 (diameterFactor ^ (1/3 : ℝ))) := by
  have h := factor_pos
  have g : Tendsto (fun n => (f.p n).z.R^3 / (f.p n).profile.A) atTop (𝓝 diameterFactor) := by
    have v := f.amplitude.inv₀ (show (1:ℝ)/diameterFactor ≠ 0 by positivity)
    simpa only [inv_div,div_one,diameterFactor] using v
  apply (g.rpow_const (p:=1/3) (Or.inl h.ne')).congr
  intro n
  have r := (f.p n).z.pos
  rw [Real.div_rpow (pow_nonneg r.le 3) (f.p n).profile.Ap.le,
    ← Real.rpow_natCast_mul r.le]
  norm_num

theorem mean_limit :
    Tendsto (fun n => halfMean (f.p n) / (f.p n).profile.A ^ (1/3 : ℝ))
      atTop (𝓝 coefficient) := by
  rw [coefficient_eq]
  apply ((mean_scaled f).mul (root_ratio f)).congr
  intro n
  rw [← mul_div_assoc,div_mul_cancel₀ _ (f.p n).z.pos.ne']

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.coefficient_pos
#print axioms ClosedSimilarity.Limits.Ray.Centroid.root_ratio
#print axioms ClosedSimilarity.Limits.Ray.Centroid.mean_limit

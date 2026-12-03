import PenalizedMigration

noncomputable section
open LengthGrowth.ActualFlow

namespace PenalizedMigration.ExplicitPenalty

/-- Positive coefficient of the certified closed-curve example. -/
def basePenalty : ℝ := 1/(2:ℝ)^66

/-- Spatial scale for a requested coefficient. -/
def radius (rate : ℝ) : ℝ := (1/(2:ℝ)^33)/Real.sqrt rate

/-- Physical time scale for the same dilation. -/
def timeFactor (rate : ℝ) : ℝ := (1/(2:ℝ)^132)/rate^2

theorem radius_pos {rate : ℝ} (hr : 0<rate) : 0<radius rate := by
  unfold radius
  positivity

theorem radius_square {rate : ℝ} (hr : 0<rate) : (radius rate)^2=basePenalty/rate := by
  rw [radius,div_pow,Real.sq_sqrt hr.le]
  norm_num [basePenalty]

theorem radius_fourth {rate : ℝ} (hr : 0<rate) : (radius rate)^4=timeFactor rate := by
  rw [show (radius rate)^4=((radius rate)^2)^2 by ring,radius_square hr,div_pow]
  norm_num [basePenalty,timeFactor]

def scaledFlow (X : ForwardImmersion) {rate : ℝ} (hp : 0<rate) : ForwardImmersion :=
  X.rescaled (radius rate) 0 (radius_pos hp) le_rfl

/-- The analytic inputs are a base penalized flow and the two externally
validated height estimates in the translated, rotated frame. The conclusion
gives the specified flow, full physical time interval and both signed
heights at every parameter point after the prescribed dilation. -/
theorem explicit_penalty_migration {X : ForwardImmersion} {T rate : ℝ}
    (base : IsPenalized X basePenalty) (hp : 0<rate)
    (timeLo : (23337304763904345168:ℝ)/10^18 ≤ T)
    (timeHi : T ≤ (23798217297168895612:ℝ)/10^18)
    (startHeight : ∀u,(9:ℝ)/40-221498412084000001/10^18 ≤ (X.position 0 u).im)
    (endHeight : ∀u,(X.position T u).im ≤ (9:ℝ)/40-232335134858823704/10^18) :
    IsPenalized (scaledFlow X hp) rate ∧ 0<T*timeFactor rate ∧
    (23337304763904345168:ℝ)/10^18*timeFactor rate ≤ T*timeFactor rate ∧
    T*timeFactor rate ≤ (23798217297168895612:ℝ)/10^18*timeFactor rate ∧
    (∀u, radius rate*(3501587915999999:ℝ)/10^18 ≤ ((scaledFlow X hp).position 0 u).im) ∧
    (∀u, ((scaledFlow X hp).position (T*timeFactor rate) u).im ≤
          -(radius rate*(7335134858823704:ℝ)/10^18)) ∧
    Crosses (scaledFlow X hp) := by
  have pr := radius_pos hp
  have pt : 0<timeFactor rate := by rw [← radius_fourth hp]; exact pow_pos pr 4
  have Tpos : 0<T := lt_of_lt_of_le (by norm_num) timeLo
  have rateEq : basePenalty/(radius rate)^2=rate := by
    apply (div_eq_iff (pow_ne_zero 2 pr.ne')).mpr
    rw [radius_square hp]
    field_simp
  have solve := rescale_equation base pr
  rw [rateEq] at solve
  have atX (u : ℝ) : ((scaledFlow X hp).position 0 u).im=radius rate*(X.position 0 u).im := by
    simp only [scaledFlow,ForwardImmersion.rescaled_position,zero_div,zero_add,Complex.smul_im,smul_eq_mul]
  have atY (u : ℝ) : ((scaledFlow X hp).position (T*timeFactor rate) u).im=radius rate*(X.position T u).im := by
    simp only [scaledFlow,ForwardImmersion.rescaled_position,← radius_fourth hp,
      mul_div_cancel_right₀ _ (pow_ne_zero 4 pr.ne'),zero_add,Complex.smul_im,smul_eq_mul]
  have early (u : ℝ) : radius rate*(3501587915999999:ℝ)/10^18 ≤ ((scaledFlow X hp).position 0 u).im := by
    rw [atX]
    have h := mul_le_mul_of_nonneg_left (startHeight u) pr.le
    linarith only [h]
  have late (u : ℝ) : ((scaledFlow X hp).position (T*timeFactor rate) u).im ≤
        -(radius rate*(7335134858823704:ℝ)/10^18) := by
    rw [atY]
    have h := mul_le_mul_of_nonneg_left (endHeight u) pr.le
    linarith only [h]
  refine ⟨solve,mul_pos Tpos pt,mul_le_mul_of_nonneg_right timeLo pt.le,
    mul_le_mul_of_nonneg_right timeHi pt.le,early,late,T*timeFactor rate,mul_pos Tpos pt,?_,?_⟩
  · exact fun u => lt_of_lt_of_le (by positivity) (early u)
  · exact fun u => lt_of_le_of_lt (late u) (neg_neg_of_pos (by positivity))

end PenalizedMigration.ExplicitPenalty

#print axioms PenalizedMigration.ExplicitPenalty.radius_fourth
#print axioms PenalizedMigration.ExplicitPenalty.explicit_penalty_migration

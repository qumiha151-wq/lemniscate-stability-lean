import SolitonClassification.FrozenCancellation

/-! A pointwise drift bound in the outgoing region. We do not divide by the
speed of the radial variable, which can vanish at a tangent crossing. -/

noncomputable section
namespace ClosedSimilarity.FrozenStress.Orbit

variable (z : Orbit)

private theorem f_square_le_one (s : ℝ) : z.f s^2 ≤ 1 := by
  unfold f
  rw [neg_sq]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (z.unit s).le

theorem phase_cubic_bound (s : ℝ) : |2*z.f s^3-z.f s| ≤ |z.f s| := by
  have w : |2*z.f s^2-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (z.f s),z.f_square_le_one s]
  rw [show 2*z.f s^3-z.f s=(2*z.f s^2-1)*z.f s by ring,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) w

theorem D_bound (s : ℝ) : |z.D s| ≤ 4/3 := by
  have u : |z.f s| ≤ 1 := by
    nlinarith only [sq_abs (z.f s),z.f_square_le_one s]
  obtain ⟨l,r⟩ := abs_le.mp ((z.phase_cubic_bound s).trans u)
  unfold D
  rw [abs_le]
  constructor <;> linarith only [l,r]

/-- The numerator is nonnegative in the small-phase region. Away from
that region its possible negative part is controlled by the radial speed. -/
theorem phase_drift_bound (s : ℝ) :
    -(32/81)*z.f s^2 ≤ (3*z.f s^2-1/3)*z.D s/9 := by
  by_cases small : z.f s^2 ≤ 1/9
  · have u : |z.f s| ≤ 1/3 := by nlinarith only [sq_abs (z.f s),small]
    have d : z.D s ≤ 0 := sub_nonpos.mpr
      ((le_abs_self _).trans ((z.phase_cubic_bound s).trans u))
    have c : 3*z.f s^2-1/3 ≤ 0 := by linarith only [small]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      (div_nonneg (mul_nonneg_of_nonpos_of_nonpos c d) (by norm_num))
  · have c : 0 ≤ 3*z.f s^2-1/3 := by linarith only [small]
    have r := mul_le_mul_of_nonneg_left (abs_le.mp (z.D_bound s)).1 c
    linarith only [r,z.f_square_le_one s]

theorem q0_drift_sharp (s : ℝ) (hs : 0 < z.h s) (lo : 0 ≤ z.q0 s)
    (hp : -3.3*z.h s ≤ z.P s)
    (he : Real.exp (-z.P s/(6*z.h s^2)) ≤ 1.6) :
    -(1.1*z.q0 s + 0.64/(z.h s*Real.sqrt (z.h s))) *
        (deriv z.h s / z.h s^2) ≤ deriv z.q0 s := by
  rw [(z.h_hasDerivAt s).deriv,(z.q0_hasDerivAt s hs).deriv,neg_add,add_mul]
  have root := Real.sqrt_pos.mpr hs
  apply add_le_add
  · calc
      _ = (-3.3*z.h s)*z.f s^2*z.q0 s/(3*z.h s^3) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) lo)
        (by positivity)
  · let E := Real.exp (-z.P s/(6*z.h s^2))
    have ep : 0 < E := Real.exp_pos _
    have d : -0.4*z.f s^2 ≤ (3*z.f s^2-1/3)*z.D s/9 := by
      linarith only [z.phase_drift_bound s,sq_nonneg (z.f s)]
    calc
      _ = 1.6*(-0.4*z.f s^2)/(z.h s^3*Real.sqrt (z.h s)) := by ring
      _ ≤ E*(-0.4*z.f s^2)/(z.h s^3*Real.sqrt (z.h s)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right he
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))) (by positivity)
      _ ≤ E*((3*z.f s^2-1/3)*z.D s/9)/(z.h s^3*Real.sqrt (z.h s)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d ep.le) (by positivity)
      _ = _ := by unfold E; ring

/-- Form used by the scalar barrier once the stress and exponential
bounds have been verified at the given point. -/
theorem q0_drift (s : ℝ) (big : 4/3 ≤ z.h s) (lo : 0 ≤ z.q0 s)
    (hp : -3.3*z.h s ≤ z.P s)
    (he : Real.exp (-z.P s/(6*z.h s^2)) ≤ 1.6) :
    -(1.1*z.q0 s + 0.64/z.h s) * (deriv z.h s / z.h s^2) ≤ deriv z.q0 s := by
  have hs : 0 < z.h s := by linarith only [big]
  have r : 1 ≤ Real.sqrt (z.h s) := by
    nlinarith only [Real.sq_sqrt hs.le,Real.sqrt_nonneg (z.h s),big]
  have m : 0 ≤ deriv z.h s := by rw [(z.h_hasDerivAt s).deriv]; exact sq_nonneg _
  apply le_trans _ (z.q0_drift_sharp s hs lo hp he)
  apply mul_le_mul_of_nonneg_right _ (div_nonneg m (sq_nonneg _))
  apply neg_le_neg
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hs
    (le_mul_of_one_le_right hs.le r))

end ClosedSimilarity.FrozenStress.Orbit
#print axioms ClosedSimilarity.FrozenStress.Orbit.D_bound
#print axioms ClosedSimilarity.FrozenStress.Orbit.q0_drift_sharp
#print axioms ClosedSimilarity.FrozenStress.Orbit.q0_drift

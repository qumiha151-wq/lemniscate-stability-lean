import LengthGrowth.ActualFlow.ScaleEndpoint

/-! Pointwise size of differences in the endpoint law. The nonlinear
part gains an extra jet factor and does not require a length factor. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 900000

def endpointRest (m k u v : ℝ) : ℝ :=
  v^2/m - m*(3*k^2*u^2 + 2*k*u^3 + u^4/2)

theorem endpointTerm_split (m k p u v : ℝ) :
    endpointTerm m k p u v = 2*p*v - 2*m*k^3*u + endpointRest m k u v := by
  unfold endpointTerm endpointRest
  ring

def endCoeff (D : ℝ) : ℝ := 24*(1+D)^3

theorem endCoeff_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ endCoeff D := by
  unfold endCoeff
  positivity

private def A (D : ℝ) : ℝ := 8*(1+D)^3

private theorem end_coeff_aux {D : ℝ} (hD : 0 ≤ D) :
    2 ≤ A D ∧ 2*D ≤ A D ∧ 4*D^3 ≤ A D ∧ 2*(3*D^2+4*D+1) ≤ A D := by
  unfold A
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg D, pow_nonneg hD 3]

variable {m k p D u v w z : ℝ}

private theorem cubic {u w : ℝ} (hu : |u| ≤ 1) (hw : |w| ≤ 1) :
    |u^2 + u*w + w^2| ≤ 2*(|u|+|w|) ∧ |u^2 + w^2| ≤ 2 := by
  have uu : |u^2| ≤ |u| := by rw [sq, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu
  have ww : |w^2| ≤ |w| := by rw [sq, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw
  have uw : |u*w| ≤ |u| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw
  constructor
  · refine (abs_add_le _ _).trans ?_
    linarith [abs_add_le (u^2) (u*w), abs_nonneg w]
  · exact (abs_add_le _ _).trans (by linarith)

private theorem polynomial (hD : 0 ≤ D) (hk : |k| ≤ D) (hu : |u| ≤ 1) (hw : |w| ≤ 1) :
    |3*k^2*(u+w) + 2*k*(u^2+u*w+w^2) + (u+w)*(u^2+w^2)/2| ≤
      (3*D^2+4*D+1) * (|u|+|w|) := by
  obtain ⟨hc, hs⟩ := cubic hu hw
  have ha := abs_add_le u w
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (|3*k^2*(u+w)| + |2*k*(u^2+u*w+w^2)|) + |(u+w)*(u^2+w^2)/2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (3*D^2*(|u|+|w|) + 2*D*(2*(|u|+|w|))) + (|u|+|w|)*2/2 := by
      simp only [abs_div, abs_mul, abs_pow]
      rw [abs_of_pos (show (0:ℝ) < 3 by norm_num), abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      gcongr
    _ = _ := by ring

private theorem rest_aux (hm : 1/2 ≤ m) (hm' : m ≤ 3/2) (hk : |k| ≤ D)
    (hu : |u| ≤ 1) (hw : |w| ≤ 1) (v z : ℝ) :
    |endpointRest m k u v - endpointRest m k w z| ≤
      A D * ((|u|+|w|)*|u-w| + (|v|+|z|)*|v-z|) := by
  have hD := (abs_nonneg k).trans hk
  have hp : 0 < m := by linarith
  have hi : |m⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hq : |m| ≤ 2 := by rw [abs_of_pos hp]; linarith
  have h := polynomial hD hk hu hw
  let P := 3*k^2*(u+w) + 2*k*(u^2+u*w+w^2) + (u+w)*(u^2+w^2)/2
  have e : endpointRest m k u v - endpointRest m k w z =
      m⁻¹ * (v+z) * (v-z) - m * P * (u-w) := by
    unfold endpointRest P
    simp only [div_eq_mul_inv]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ 2*(|v|+|z|)*|v-z| + 2*((3*D^2+4*D+1)*(|u|+|w|))*|u-w| := by
      simp only [abs_mul]
      have hP : |P| ≤ (3*D^2+4*D+1)*(|u|+|w|) := h
      have hv := abs_add_le v z
      gcongr
    _ = 2*((|v|+|z|)*|v-z|) + 2*(3*D^2+4*D+1)*((|u|+|w|)*|u-w|) := by ring
    _ ≤ _ := by
      rw [mul_add (A D), add_comm (A D * _)]
      exact add_le_add (mul_le_mul_of_nonneg_right (end_coeff_aux hD).1 (by positivity))
        (mul_le_mul_of_nonneg_right (end_coeff_aux hD).2.2.2 (by positivity))

private theorem collect_terms {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*c + b*d ≤ (a+b)*(c+d) := by
  nlinarith only [mul_nonneg ha hd, mul_nonneg hb hc]

theorem endpointRest_point (hm : 1/2 ≤ m) (hm' : m ≤ 3/2) (hk : |k| ≤ D)
    (hu : |u| ≤ 1) (hw : |w| ≤ 1) (v z : ℝ) :
    |endpointRest m k u v - endpointRest m k w z| ≤
      endCoeff D * ((|u|+|w|+|v|+|z|) * (|u-w|+|v-z|)) := by
  have hD := (abs_nonneg k).trans hk
  have hA : 0 ≤ A D := by linarith [(end_coeff_aux hD).1]
  refine (rest_aux hm hm' hk hu hw v z).trans ?_
  rw [add_assoc (|u|+|w|)]
  exact mul_le_mul (show A D ≤ endCoeff D by
    rw [show endCoeff D = 3*A D by unfold endCoeff A; ring]; linarith only [hA]) (collect_terms (by positivity) (by positivity)
    (abs_nonneg _) (abs_nonneg _)) (by positivity) (endCoeff_nonneg hD)

theorem endpointTerm_point (hm : 1/2 ≤ m) (hm' : m ≤ 3/2) (hk : |k| ≤ D) (hp : |p| ≤ D)
    (hu : |u| ≤ 1) (hw : |w| ≤ 1) (v z : ℝ) :
    |endpointTerm m k p u v - endpointTerm m k p w z| ≤
      endCoeff D * ((1+|v|+|z|) * (|u-w|+|v-z|)) := by
  have hD := (abs_nonneg k).trans hk
  have hA : 0 ≤ A D := by linarith [(end_coeff_aux hD).1]
  have hm₂ : |m| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have h₁ : |2*p| ≤ A D := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans (end_coeff_aux hD).2.1
  have h₂ : |2*m*k^3| ≤ A D := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    refine le_trans ?_ (end_coeff_aux hD).2.2.1
    rw [show (4:ℝ) = 2*2 by norm_num]
    gcongr
  have e : endpointTerm m k p u v - endpointTerm m k p w z =
      (2*p*(v-z) - 2*m*k^3*(u-w)) + (endpointRest m k u v - endpointRest m k w z) := by
    rw [endpointTerm_split, endpointTerm_split]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (le_trans
    (add_le_add (abs_sub _ _) (rest_aux hm hm' hk hu hw v z)) ?_)
  rw [abs_mul (2*p), abs_mul (2*m*k^3)]
  calc
    _ ≤ (A D * |v-z| + A D * |u-w|) +
        A D * (2*|u-w| + (|v|+|z|)*|v-z|) := by
      have h : |u|+|w| ≤ 2 := by linarith
      gcongr
    _ ≤ A D * (3 + (|v|+|z|)) * (|u-w|+|v-z|) := by
      nlinarith only [mul_nonneg hA (abs_nonneg (v-z)),
        mul_nonneg (mul_nonneg hA (add_nonneg (abs_nonneg v) (abs_nonneg z))) (abs_nonneg (u-w))]
    _ ≤ _ := by
      rw [show endCoeff D = 3*A D by unfold endCoeff A; ring,
        ← mul_assoc (3*A D), mul_comm 3 (A D), mul_assoc (A D) 3]
      gcongr (A D) * ?_ * _
      linarith [abs_nonneg v, abs_nonneg z]

#print axioms endpointRest_point
#print axioms endpointTerm_point

end LengthGrowth.RotatingFront.Rows.Join

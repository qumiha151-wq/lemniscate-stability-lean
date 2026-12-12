import LengthGrowth.ActualFlow.WaveDiff

/-! Sharp projected chord bounds. The Euclidean coefficient avoids losing a
factor when the two coordinate projections have comparable size. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join
open Real

theorem chord_sq (c d : ℝ) :
    (sin c - sin d)^2 + (cos c - cos d)^2 ≤ |c-d|^2 := by
  have ht := cos_two_mul_eq_one_sub ((c-d)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  have hs : sin ((c-d)/2)^2 ≤ ((c-d)/2)^2 := sin_sq_le_sq
  rw [sq_abs]
  calc
    _ = 2 - 2 * cos (c-d) := by
      rw [cos_sub]
      nlinarith only [sin_sq_add_cos_sq c, sin_sq_add_cos_sq d]
    _ ≤ _ := by rw [ht]; nlinarith only [hs]

theorem chord_project {a b B : ℝ} (hB : 0 ≤ B) (hab : a^2 + b^2 ≤ B^2) (c d : ℝ) :
    |a * (sin c - sin d) + b * (cos c - cos d)| ≤ B * |c-d| := by
  apply le_of_sq_le_sq _ (mul_nonneg hB (abs_nonneg _))
  rw [sq_abs,mul_pow]
  refine le_trans ?_ (mul_le_mul hab (chord_sq c d)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  nlinarith only [sq_nonneg (a * (cos c - cos d) - b * (sin c - sin d))]

private theorem projected_change {a b c d u v X Z B : ℝ}
    (hB : 0 ≤ B) (hab : a^2 + b^2 ≤ B^2) (hc : |c| ≤ X) (he : |c-d| ≤ Z) :
    |(a * (u * sin c) + b * (u * (cos c - 1))) -
      (a * (v * sin d) + b * (v * (cos d - 1)))| ≤ B * (|u-v| * X + |v| * Z) := by
  have h₀ : |a * sin c + b * (cos c - 1)| ≤ B * X := by
    have h := chord_project hB hab c 0
    rw [sin_zero,cos_zero,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc hB)
  have h₁ := (chord_project hB hab c d).trans (mul_le_mul_of_nonneg_left he hB)
  rw [show (a * (u * sin c) + b * (u * (cos c - 1))) -
      (a * (v * sin d) + b * (v * (cos d - 1))) =
      (u-v) * (a * sin c + b * (cos c - 1)) +
        v * (a * (sin c - sin d) + b * (cos c - cos d)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))).trans_eq (by ring)

theorem chord_euclidean_min {a b c d u v X Y Z B : ℝ}
    (hB : 0 ≤ B) (hab : a^2 + b^2 ≤ B^2)
    (hc : |c| ≤ X) (hd : |d| ≤ Y) (he : |c-d| ≤ Z) :
    |(a * (u * sin c) + b * (u * (cos c - 1))) -
      (a * (v * sin d) + b * (v * (cos d - 1)))| ≤
        min (B * (|u-v| * X + |v| * Z)) (B * (|u-v| * Y + |u| * Z)) := by
  refine le_min (projected_change hB hab hc he) ?_
  rw [abs_sub_comm,abs_sub_comm u v]
  exact projected_change hB hab hd (by rwa [abs_sub_comm])

theorem chord_euclidean {a b c d u v X Y Z B : ℝ}
    (hB : 0 ≤ B) (hab : a^2 + b^2 ≤ B^2)
    (hc : |c| ≤ X) (hd : |d| ≤ Y) (he : |c-d| ≤ Z) :
    |(a * (u * sin c) + b * (u * (cos c - 1))) -
      (a * (v * sin d) + b * (v * (cos d - 1)))| ≤ B * (|u-v| * X + |v| * Z) :=
  (chord_euclidean_min hB hab hc hd he).trans (min_le_left _ _)

theorem chord_point {a b c d u v X Y Z B : ℝ} (hab : |a|+|b| ≤ B)
    (hc : |c| ≤ X) (hd : |d| ≤ Y) (he : |c-d| ≤ Z) :
    |(a * (u * sin c) + b * (u * (cos c - 1))) -
      (a * (v * sin d) + b * (v * (cos d - 1)))| ≤ B * (|u-v| * X + |v| * Z) := by
  have h := add_nonneg (abs_nonneg a) (abs_nonneg b)
  refine chord_euclidean (h.trans hab) ?_ hc hd he
  refine le_trans ?_ (pow_le_pow_left₀ h hab 2)
  rw [add_sq,sq_abs,sq_abs]
  linarith only [mul_nonneg (abs_nonneg a) (abs_nonneg b)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.chord_euclidean
#print axioms LengthGrowth.RotatingFront.Rows.Join.chord_point

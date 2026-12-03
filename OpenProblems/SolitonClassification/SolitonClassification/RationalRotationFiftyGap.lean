import SolitonClassification.Rotating.FloquetPencil
import Mathlib.Tactic.FieldSimp

namespace SolitonClassification.Rotating.RationalRotationFiftyGap

/-- Any distinct turn fraction in the certified window has a large
numerator, which gives the absolute tangent turning when the fraction is reduced. -/
theorem turn_gap {m d : ℕ} (hd : 0 < d) (hne : 50*m ≠ 51*d)
    (hclose : |(m:ℝ)/d - 51/50| ≤ 1/10^37) : 2*10^35 < m := by
  have hn : (50:ℤ)*m ≠ 51*d := by exact_mod_cast hne
  have hi : (1:ℤ) ≤ |(50:ℤ)*m-51*d| := by
    rcases lt_or_gt_of_ne hn with h | h
    · rw [abs_of_neg (sub_neg.mpr h)]
      omega
    · rw [abs_of_pos (sub_pos.mpr h)]
      omega
  have hr : (1:ℝ) ≤ |50*(m:ℝ)-51*d| := by exact_mod_cast hi
  have hdpos : (0:ℝ)<d := by exact_mod_cast hd
  have hmul : (50*(d:ℝ))*((m:ℝ)/d-51/50) = 50*m-51*d := by
    field_simp
  have hg : |50*(m:ℝ)-51*d| ≤ (50*(d:ℝ))*(1/10^37) := by
    rw [← hmul,abs_mul,abs_of_pos (show 0<50*(d:ℝ) by positivity)]
    exact mul_le_mul_of_nonneg_left hclose (by positivity)
  have hden : (2*10^35:ℝ) ≤ d := by linarith
  have hfrac : (1:ℝ)< (m:ℝ)/d := by
    have hlow := (abs_le.mp hclose).1
    linarith
  have habove := (lt_div_iff₀ hdpos).mp hfrac
  have : (2*10^35:ℝ)<m := by linarith
  exact_mod_cast this

/-- Along a continuous transverse determinant, the two indices certified
for the reference and fifty-block returns force an interior degeneracy. -/
theorem transverse_neutral_on_joining_path {D : ℝ → ℝ} {x y z a b c : ℝ}
    (continuous_det : ContinuousOn D (Set.Icc 0 1))
    (prior : D 0 = (1-x)*(1-y)*(1-z)) (hx : x < 0) (hy : y < 0) (hz : 1 < z)
    (fifty : D 1 = (1-a)*(1-b)*(1-c)) (ha : a < 1) (hb : b < 1) (hc : c < 1) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, D t = 0 := by
  have before : D 0 < 0 := by
    rw [prior]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  have after : 0 < D 1 := by
    rw [fifty]
    exact mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr hc)
  exact intermediate_value_Ioo (by norm_num) continuous_det ⟨before,after⟩

end SolitonClassification.Rotating.RationalRotationFiftyGap

#print axioms SolitonClassification.Rotating.RationalRotationFiftyGap.turn_gap
#print axioms SolitonClassification.Rotating.RationalRotationFiftyGap.transverse_neutral_on_joining_path

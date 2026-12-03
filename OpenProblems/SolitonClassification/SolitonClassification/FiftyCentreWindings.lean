import SolitonClassification.RationalRotationFiftyGap

namespace ClosedSimilarity.FiftyCentreWindings

/-- Every sufficiently large prescribed centre winding occurs among these
reduced holonomy fractions. The tangent numerator is 51n+1. -/
theorem prescribed_centre_winding (n : ℕ) (hn : 4*10^33 ≤ n) :
    (51*n+1).Coprime (50*n+1) ∧
    |((51*(n:ℝ)+1)/(50*n+1))-51/50| < 1/10^37 ∧
    (51*n+1)-(50*n+1)=n := by
  refine ⟨?_,?_,by omega⟩
  · let g := Nat.gcd (51*n+1) (50*n+1)
    have ha : g ∣ 50*(51*n+1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
    have hb : g ∣ 51*(50*n+1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
    have h := Nat.dvd_sub hb ha
    have step : 51*(50*n+1)-50*(51*n+1)=1 := by omega
    rw [step] at h
    exact Nat.dvd_one.mp h
  · have bound : (4*10^33:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have pos : 0 < 50*(n:ℝ)+1 := by positivity
    have identity : ((51*(n:ℝ)+1)/(50*n+1))-51/50 = -(1/(50*(50*n+1))) := by
      field_simp
      ring
    rw [identity,abs_neg,abs_of_pos (by positivity)]
    apply div_lt_div_of_pos_left (by norm_num) (by norm_num)
    linarith

/-- The first noncentral centre winding in this explicit window is sharply
4·10^33. Here the reduced angular numerator is n+d. -/
theorem centre_winding_gap {n d : ℕ} (hd : 0 < d) (hne : 50*n ≠ d)
    (hclose : |(n:ℝ)/d-1/50| ≤ 1/10^37) : 4*10^33 ≤ n := by
  have hn : 50*(n:ℤ) ≠ d := by exact_mod_cast hne
  have hi : (1:ℤ) ≤ |50*(n:ℤ)-d| := by
    rcases lt_or_gt_of_ne hn with h | h
    · rw [abs_of_neg (sub_neg.mpr h)]
      omega
    · rw [abs_of_pos (sub_pos.mpr h)]
      omega
  have hr : (1:ℝ) ≤ |50*(n:ℝ)-d| := by exact_mod_cast hi
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have hmul : 50*(d:ℝ)*((n:ℝ)/d-1/50)=50*n-d := by field_simp
  have hg : |50*(n:ℝ)-d| ≤ (50*(d:ℝ))*(1/10^37) := by
    rw [←hmul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<50*d)]
    exact mul_le_mul_of_nonneg_left hclose (by positivity)
  have den : (2*10^35:ℝ) ≤ d := by linarith
  have low : (1/50-1/10^37:ℝ) ≤ (n:ℝ)/d := by linarith [(abs_le.mp hclose).1]
  have amount := (le_div_iff₀ dp).mp low
  have above : (4*10^33:ℝ) < (n:ℝ)+1 := by linarith
  have discrete : 4*10^33 < n+1 := by exact_mod_cast above
  omega

end ClosedSimilarity.FiftyCentreWindings

#print axioms ClosedSimilarity.FiftyCentreWindings.prescribed_centre_winding
#print axioms ClosedSimilarity.FiftyCentreWindings.centre_winding_gap

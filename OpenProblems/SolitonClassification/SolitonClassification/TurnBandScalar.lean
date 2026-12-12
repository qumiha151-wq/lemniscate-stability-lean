import SolitonClassification.TurnBandWallis
import SolitonClassification.ZeroTurnCircleRigidity

noncomputable section
open Set Real MeasureTheory
namespace ClosedSimilarity.TurnBand
open LowBending.ClosedFrenetCurve LowBending.ClosedFrenetCurve.ZeroTurnScalar

theorem action_band {a : ℝ} (ha : π/2 < a) (hπ : a < π)
    (upper : 16 * (zeroTurnAction a) ^ 2 ≤ 36 * π * (-cos a)) :
    39 / 50 < sin (a/2) ^ 2 ∧ sin (a/2) ^ 2 < 7 / 8 := by
  have ap : 0 < a := by linarith [pi_pos]
  let m := sin (a/2)^2
  have ca : cos a = 1-2*m := by
    have eq := cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at eq
    dsimp only [m]
    nlinarith only [eq,sin_sq_add_cos_sq (a/2)]
  have cn := cos_neg_of_pi_div_two_lt_of_lt ha (by linarith [pi_pos])
  have hm : 1/2 < m := by linarith only [cn,ca]
  have h1 : m < 1 := by
    have cp := cos_pos_of_mem_Ioo (x:=a/2) ⟨by linarith [pi_pos],by linarith⟩
    dsimp only [m]
    nlinarith only [sq_pos_of_pos cp,sin_sq_add_cos_sq (a/2)]
  have mn : 0 ≤ m := by linarith
  have bound := elliptic_band_lower mn h1
  have arc : zeroTurnAction a = (2*√2*m)*ellipticIntegral m :=
    ClosedSimilarity.ZeroTurnCalibration.half_angle_substitution ap hπ
  have sqr : 16*(zeroTurnAction a)^2 = 128*(m*ellipticIntegral m)^2 := by
    rw [arc]
    ring_nf
    norm_num
    ring
  rw [sqr,ca] at upper
  have rn : 0 ≤ R12 m := by unfold R12; positivity
  have power := pow_le_pow_left₀ (show 0 ≤ m * (π/4*R12 m) by positivity)
    (mul_le_mul_of_nonneg_left bound mn) 2
  apply polynomial_band hm
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [power,upper]

private theorem sine_lo : sin (59/100:ℝ) < 14/25 := by
  have h := abs_le.mp (sin_bound (by norm_num : |(59/100:ℝ)| ≤ 1))
  norm_num at h
  linarith

private theorem sine_hi : 3/4 < sin (427/500:ℝ) := by
  have h := sin_gt_sub_cube (by norm_num : (0:ℝ) < 427/500)
  linarith only [h]

theorem angle_band {a : ℝ} (ha : π/2 < a) (hπ : a < π)
    (upper : 16 * (zeroTurnAction a) ^ 2 ≤ 36 * π * (-cos a)) :
    4.32 < 2*a ∧ 2*a < 4.85 := by
  obtain ⟨lo,hi⟩ := action_band ha hπ upper
  have trig : sin (a-π/2) = 2*sin (a/2)^2-1 := by
    rw [sin_sub_pi_div_two]
    have eq := cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at eq
    nlinarith only [eq,sin_sq_add_cos_sq (a/2)]
  constructor
  · by_contra! small
    have mono := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos] : -(π/2) ≤ a-π/2)
      (by linarith [pi_gt_d4] : (59/100:ℝ) ≤ π/2)
      (by linarith [pi_gt_d4] : a-π/2 ≤ 59/100)
    linarith only [trig,lo,mono,sine_lo]
  by_contra! large
  have mono := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π/2) ≤ (427/500:ℝ))
    (by linarith : a-π/2 ≤ π/2)
    (by linarith [pi_lt_d4] : 427/500 ≤ a-π/2)
  linarith only [trig,hi,mono,sine_hi]

theorem frequency_band {T : ℝ} (lo : 4.32 < T) (hi : T < 4.85) :
    5/12 ≤ (π/T)^2 ∧ (π/T)^2 ≤ 53/100 ∧
    -(1/2) ≤ (T/π)^2 - 9/4 ∧ (T/π)^2 - 9/4 ≤ 3/20 ∧ 9/10 < |sin T| := by
  have tp : 0 < T := by linarith
  have tu := pow_le_pow_left₀ tp.le hi.le 2
  have tl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.32) lo.le 2
  have pu := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  have pl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [tu,pl]
  · rw [div_pow,div_le_iff₀ (by positivity)]
    linarith only [tl,pu]
  · rw [le_sub_iff_add_le,div_pow,le_div_iff₀ (by positivity)]
    linarith only [tl,pu]
  · rw [sub_le_iff_le_add,div_pow,div_le_iff₀ (by positivity)]
    linarith only [tu,pl]
  let y := T - 3*π/2
  have bound : |y| ≤ 2/5 := by
    dsimp only [y]
    exact abs_le.mpr ⟨by linarith [pi_lt_d4],by linarith [pi_gt_d4]⟩
  have sq := pow_le_pow_left₀ (abs_nonneg y) bound 2
  rw [sq_abs] at sq
  have four := pow_le_pow_left₀ (abs_nonneg y) bound 4
  have close := (abs_le.mp (cos_bound (show |y| ≤ 1 by linarith))).1
  have c : 9/10 < cos y := by linarith only [sq,four,close]
  have eq : sin T = -cos y := by
    rw [show T = y + π + π/2 by dsimp only [y]; ring,sin_add_pi_div_two,cos_add_pi]
  rw [eq,abs_neg]
  exact c.trans_le (le_abs_self _)

end ClosedSimilarity.TurnBand
#print axioms ClosedSimilarity.TurnBand.angle_band
#print axioms ClosedSimilarity.TurnBand.frequency_band

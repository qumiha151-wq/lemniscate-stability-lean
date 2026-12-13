import LengthGrowth.ActualFlow.ArcVelBase

/-! Spatial compatibility of the geometric velocities on the closed
quarter. Spatial derivatives at the endpoints are taken from within
the interval. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join.UnitFlow
set_option maxHeartbeats 850000

variable {t z R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

private theorem turn_formula {L : ℝ} (hL : 0 < L) (k p q s A d : ℝ) :
    -(L⁻¹)^3*s - ((3/2*L⁻¹*(2*k*p))*p + (3/2*L⁻¹*k^2)*q) +
      (p*A + k*(L*(1/2-k*((L⁻¹)^2*q+k^3/2))-d)) =
    -d*k + L*(-(L⁻¹)^4*s + (-(5/2)*k^2*((L⁻¹)^2*q) - 3*k*(L⁻¹*p)^2 -
      1/2*k^5 + 1/2*k + A*(L⁻¹*p))) := by
  field_simp
  ring

variable (h : UnitFlow R ω l W Q)
include h

theorem arc_slope_deriv (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (W t 1) (stripJet (fun r => W r 0) 2 t z) (Icc 0 1) z := by
  have he (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      W t 1 y = stripJet (fun r => W r 0) 1 t y :=
    h.strip_field_eq ht.le 1 hy
  exact (h.space_deriv ht le_rfl 1 t ⟨le_rfl,le_rfl⟩ z hz).congr he (he z hz)

theorem arcA_deriv (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (arcA l W t)
      (l t * (1/2 - W t 0 z * arcF l W t z) - fixedDrift (l t) (W t) 1)
      (Icc 0 1) z := by
  have hk := (h.mode_slope ht.le z).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hp := (h.arc_slope_deriv ht hz).const_mul (l t)⁻¹
  have hi := (read_ftc (h.density_cont.uncurry_left t) z).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hd := ((hasDerivAt_id' z).mul_const (fixedDrift (l t) (W t) 1)).hasDerivWithinAt
    (s := Icc (0:ℝ) 1)
  apply (((hk.neg.mul hp).add (hi.const_mul (l t))).sub hd).congr_deriv
  have hl := zero_lt_one.trans_le (h.lower t)
  simp only [stripDensity,arcF,Pi.neg_apply]
  field_simp
  ring

theorem arcF_deriv (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (arcF l W t)
      (l t * (W t 0 z * arcA l W t z - arcTurn l W t z)) (Icc 0 1) z := by
  have hk := (h.mode_slope ht.le z).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hq := h.space_deriv ht le_rfl 2 t ⟨le_rfl,le_rfl⟩ z hz
  apply ((hq.const_mul (((l t)⁻¹)^2)).add ((hk.fun_pow 3).div_const 2)).congr_deriv
  have hl := zero_lt_one.trans_le (h.lower t)
  unfold arcTurn
  norm_num
  field_simp
  ring

theorem arcTurn_deriv (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (arcTurn l W t)
      (-fixedDrift (l t) (W t) 1 * W t 0 z + l t * stripRhs l W t z) (Icc 0 1) z := by
  have hk := (h.mode_slope ht.le z).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hp := h.arc_slope_deriv ht hz
  have hr := h.space_deriv ht le_rfl 3 t ⟨le_rfl,le_rfl⟩ z hz
  have hc := ((hk.fun_pow 2).const_mul (3/2*(l t)⁻¹)).mul hp
  apply (((hr.const_mul (-((l t)⁻¹)^3)).sub hc).add (hk.mul (h.arcA_deriv ht hz))).congr_deriv
  simp only [Nat.cast_ofNat,show 2-1 = (1:ℕ) from rfl,pow_one]
  exact turn_formula (zero_lt_one.trans_le (h.lower t)) (W t 0 z) (W t 1 z)
    (stripJet (fun r => W r 0) 2 t z) (stripJet (fun r => W r 0) 4 t z)
    (arcA l W t z) (fixedDrift (l t) (W t) 1)

#print axioms arc_slope_deriv
#print axioms arcA_deriv
#print axioms arcF_deriv
#print axioms arcTurn_deriv

end LengthGrowth.RotatingFront.Rows.Join.UnitFlow

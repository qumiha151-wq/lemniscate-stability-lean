import SolitonClassification.PhysicalJointThreshold

noncomputable section
namespace ClosedSimilarity.OneTurnThreshold

/-- A sharper joint-test coefficient over the full variance ratio interval. -/
theorem joint_test_sixty_one {t s : ℝ} (ht : 0≤t) (cap : t≤2)
    (mass : s^2=(1+t)*(9+t)) :
    (1+t)*(3-t+s)≤6+(178/25)*t := by
  have diff : 0≤1700+1384*t-1100*t^2 := by
    nlinarith only [ht,sub_nonneg.mpr cap,mul_nonneg ht (sub_nonneg.mpr cap)]
  have square : ((1+t)*s)^2≤(3+(128/25)*t+t^2)^2 := by
    rw [mul_pow,mass]
    nlinarith only [mul_nonneg ht diff]
  have upper := le_of_sq_le_sq square (show 0≤3+(128/25)*t+t^2 by positivity)
  linarith only [upper]

theorem scaled_sixty_one {P V X : ℝ} (hp : 0≤P) (hv : 0≤V) (cap : V≤2*P)
    (h : X^2≤(P+V)^3*(9*P+V)) : X≤3*P^2+(128/25)*P*V+V^2 := by
  have dk : 0≤1700*P^2+1384*P*V-1100*V^2 := by
    nlinarith only [mul_nonneg hp hv,mul_nonneg hp (sub_nonneg.mpr cap),mul_nonneg hv (sub_nonneg.mpr cap)]
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans (by nlinarith only [mul_nonneg (mul_nonneg hp hv) dk])

/-- Homogeneous passage from the two real-function inequalities to the
dimensionless Nash and fourth-moment relation. -/
theorem combine_sign_moments {L V Q A B M I : ℝ}
    (l : 0<L) (v : 0<V) (q : 0≤Q) (a : 0≤A) (b : 0≤B)
    (total : V=A+B) (mass : M^2*V≤L*(A*B))
    (gn : 3*I^2≤(A^3+B^3)*Q)
    (nh : (16*Real.pi^2/27)*(A^3+B^3)≤M^4*Q) :
    3*(L*I/V^2)^2+4*Real.pi*(L*I/V^2)≤L^2*Q/V := by
  let T:=A*B
  have tp : 0≤T:=mul_nonneg a b
  have ms : (M^2*V)^2≤(L*T)^2 := sq_le_sq' (le_trans (neg_nonpos.mpr (mul_nonneg l.le tp))
    (mul_nonneg (sq_nonneg M) v.le)) mass
  have bandSq : (4*Real.pi*V*I)^2≤(3*Q*L*T)^2 := by
    calc
      _ ≤ (16*Real.pi^2/3)*V^2*((A^3+B^3)*Q) := by
        nlinarith only [mul_le_mul_of_nonneg_left gn (show 0≤16*Real.pi^2*V^2 by positivity)]
      _ ≤ 9*V^2*M^4*Q^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right nh (show 0≤9*V^2*Q by positivity)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ms (show 0≤9*Q^2 by positivity)]
  have band := le_of_sq_le_sq bandSq (by positivity)
  have comb : 3*L*I^2+4*Real.pi*I*V^2≤L*V^3*Q := by
    have ex : V^3=A^3+B^3+3*V*T := by dsimp only [T];rw [total];ring
    nlinarith only [mul_le_mul_of_nonneg_right band v.le,mul_le_mul_of_nonneg_left gn l.le,
      congrArg (fun x:ℝ=>L*x*Q) ex]
  apply le_of_mul_le_mul_right (a:=V^4) _ (pow_pos v 4)
  calc
    _ = L*(3*L*I^2+4*Real.pi*I*V^2) := by field_simp
    _ ≤ L*(L*V^3*Q) := mul_le_mul_of_nonneg_left comb l.le
    _ = _ := by field_simp

/-- At the explicit comparison-curve energy the two interpolation estimates
alone contradict a nonnegative rate, without a Fourier closure assumption. -/
theorem no_first_band_needed {d q z : ℝ} (hz : 0≤z)
    (cap : d≤(37069/5000)*Real.pi^2)
    (fourth : 2*(q+(61/50)*(4*Real.pi^2))≤d*z)
    (nash : 3*z^2+4*Real.pi*z≤q) : False := by
  have piBound : (37069/5000)*Real.pi<233/10 := by linarith only [Real.pi_lt_d4]
  have dBound : d≤(233/10)*Real.pi := by
    linarith only [cap,mul_le_mul_of_nonneg_right piBound.le Real.pi_pos.le]
  nlinarith only [fourth,nash,mul_le_mul_of_nonneg_right dBound hz,
    sq_nonneg (z-(51/40)*Real.pi),sq_pos_of_pos Real.pi_pos]

end ClosedSimilarity.OneTurnThreshold
#print axioms ClosedSimilarity.OneTurnThreshold.no_first_band_needed

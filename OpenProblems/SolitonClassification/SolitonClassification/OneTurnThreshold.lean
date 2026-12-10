import SolitonClassification.LowBendingProfileRigidity

noncomputable section
namespace ClosedSimilarity.OneTurnThreshold

/-- Joint testing of the force ball against four times the mean minus the
curvature gives a coefficient of at least six fifths in mean-square units. -/
theorem joint_test_constant {t s : ℝ} (ht : 0≤t) (ht' : t≤2)
    (hs : 0≤s) (hs' : s^2=(1+t)*(9+t)) :
    (1+t)*(3-t+s)≤6+(36/5)*t := by
  have q : 0≤(3+26/5*t+t^2)^2-((1+t)*s)^2 := by
    rw [mul_pow,hs']
    nlinarith only [mul_nonneg ht (sq_nonneg t),
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht'),mul_nonneg ht (sub_nonneg.mpr ht'),
      ht,sq_nonneg t]
  have nz : 0<3+26/5*t+t^2+(1+t)*s := by positivity
  have le : (1+t)*s≤3+26/5*t+t^2 := by
    by_contra! hn
    nlinarith only [q,mul_pos (sub_pos.mpr hn) nz]
  linarith

/-- The unit tangent closure estimate bounds the energy fraction of
the first pair of curvature frequencies. -/
theorem first_band {d m r : ℝ} (hm : 197/5≤m) (hd : d≤74)
    (hr : 0≤r) (h1 : r≤1) (hc : 32*m*r≤d*(1+3*r)^2) : r<1/10 := by
  by_contra! h
  nlinarith only [hc,mul_nonneg (sub_nonneg.mpr hm) hr,
    mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (1+3*r)),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1),h]

theorem nash_peak (t : ℝ) : 0≤t^4-(256/27)*(t-1) := by
  have id : t^4-(256/27)*(t-1)=(t-4/3)^2*((t+4/3)^2+32/9) := by ring
  rw [id]
  positivity

/-- Simultaneous weight inequalities are impossible at a once-turning
nonconstant nondecreasing slice with normalized defect at most 74. -/
theorem one_turn_exclusion {m d r q a z : ℝ}
    (hm : 197/5≤m) (hd : d≤74) (hr : 0≤r) (h1 : r≤1)
    (hc : 32*m*r≤d*(1+3*r)^2) (hq : m*(4-3*r)≤q) (ha : 6/5*m≤a)
    (hz : 0≤z) (hb : 2*(q+a)≤d*z) (hn : 3*z^2+(314/25)*z≤q) : False := by
  have band := first_band hm hd hr h1 hc
  have qlo : 145≤q := by
    nlinarith only [hq,band,mul_nonneg (sub_nonneg.mpr hm) (show 0≤4-3*r by linarith)]
  have alo : 47≤a := by linarith
  let u:ℝ:=(q+47)/37
  have un : 0≤u := by dsimp [u];linarith
  have uz : u≤z := by
    dsimp only [u];nlinarith only [hb,alo,mul_nonneg (sub_nonneg.mpr hd) hz]
  have hsmall : 3*u^2+(314/25)*u≤q := by
    nlinarith only [hn,sq_le_sq' (show -z≤u by linarith) uz,uz]
  dsimp only [u] at hsmall
  nlinarith only [hsmall,sq_nonneg (q-145),qlo]

end ClosedSimilarity.OneTurnThreshold
#print axioms ClosedSimilarity.OneTurnThreshold.one_turn_exclusion

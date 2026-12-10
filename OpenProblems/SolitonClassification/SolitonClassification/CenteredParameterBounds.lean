import SolitonClassification.CenteredRotatingStress

noncomputable section
namespace ClosedSimilarity.ShootingEstimate

/-- Compact parameter bounds for the normalized half-period certificate.
The geometric inputs are the two half-period moments, Cauchy--Schwarz,
the radius bound, and the endpoint lower estimate for tangential support. -/
theorem centered_parameter_box {d E P Q v b:ℝ}
    (dp:0<d) (ep:0<E) (low:28<d*E) (cap:d*E≤9*Real.pi)
    (cauchy:2*d^2≤E^2) (radius: P≤d^3/12)
    (stress:P=E/2+b^2*Q) (qlower:64≤15*E^3*Q)
    (slope:|v|≤E^2/4+Real.sqrt (d*E/2)) :
    7/2<d ∧ d<9/2 ∧ E<81/10 ∧ |v|<21 ∧ |b|<22 := by
  have bd:9*Real.pi<198/7:=by linarith only [Real.pi_lt_d4]
  have eu:d*E<198/7:=cap.trans_lt bd
  have qn:0≤Q:=by
    by_contra! n
    have neg:=mul_neg_of_pos_of_neg (show 0<15*E^3 by positivity) n
    linarith only [neg,qlower]
  have re:E/2≤d^3/12:=by
    rw [stress] at radius
    linarith only [radius,mul_nonneg (sq_nonneg b) qn]
  have ml:=mul_le_mul_of_nonneg_left re dp.le
  have pow4:168<d^4:=by nlinarith only [low,ml]
  have dl:7/2<d:=by
    by_contra! h
    have sm:=pow_le_pow_left₀ dp.le h 4
    nlinarith only [sm,pow4]
  have ru:2*d^4≤(d*E)^2:=by nlinarith only [mul_le_mul_of_nonneg_left cauchy (sq_nonneg d)]
  have du:d<9/2:=by
    by_contra! h
    have big:=pow_le_pow_left₀ (show (0:ℝ)≤9/2 by norm_num) h 4
    have sm:=pow_le_pow_left₀ (mul_nonneg dp.le ep.le) eu.le 2
    nlinarith only [ru,big,sm]
  have ecap:E<81/10:=by nlinarith only [mul_lt_mul_of_pos_right dl ep,eu]
  have sqcap:=pow_le_pow_left₀ ep.le ecap.le 2
  have sr:Real.sqrt (d*E/2)<4:=(Real.sqrt_lt' (by norm_num)).mpr (by nlinarith only [eu])
  have vcap:|v|<21:=by nlinarith only [slope,sqcap,sr]
  have eb:b^2*Q≤d^3/12:=by rw [stress] at radius;linarith only [radius,ep]
  have prod:=mul_le_mul_of_nonneg_left eb (show 0≤15*E^3 by positivity)
  have lb:=mul_le_mul_of_nonneg_left qlower (sq_nonneg b)
  have cub:=pow_le_pow_left₀ (mul_nonneg dp.le ep.le) eu.le 3
  have bc:b^2<22^2:=by nlinarith only [prod,lb,cub]
  have pitch:|b|<22:=by
    by_contra! bad
    have s:=pow_le_pow_left₀ (show (0:ℝ)≤22 by norm_num) bad 2
    rw [sq_abs] at s
    linarith only [s,bc]
  exact ⟨dl,du,ecap,vcap,pitch⟩

end ClosedSimilarity.ShootingEstimate
#print axioms ClosedSimilarity.ShootingEstimate.centered_parameter_box

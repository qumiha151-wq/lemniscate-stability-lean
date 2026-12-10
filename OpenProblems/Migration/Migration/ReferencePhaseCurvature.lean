import Migration.ReferenceLabelDensity
import Migration.ReferenceThirdSlope

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes MaterialGauge OneSided ProjectedAngle

private abbrev K := reciprocal (-discarded)
private def C (p : ℝ) := (K p).re
private def S (p : ℝ) := (K p).im
private def B (p : ℝ) := (-Complex.I * K p * (K p - 1)).re

private theorem dC (p : ℝ) : HasDerivAt C (B p) p :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt p (reciprocal_derivative negative_mean_small p)

private theorem bounds (p : ℝ) :
    |C p-1| ≤ 2/(10:ℝ)^33 ∧ |C p| ≤ 2 ∧ |S p| ≤ 2/(10:ℝ)^33 ∧ |B p| ≤ 4/(10:ℝ)^33 := by
  have h : ‖K p-1‖ ≤ 2/(10:ℝ)^33 := by
    apply (reciprocal_offset negative_mean_small p).trans
    rw [norm_neg]
    apply (div_le_iff₀ (sub_pos.mpr discarded_lt_one)).mpr
    linarith only [discarded_le_1296e36]
  have k : ‖K p‖ ≤ 2 := by
    have e := norm_add_le (K p-1) 1
    rw [sub_add_cancel,norm_one] at e
    linarith only [e,h]
  refine ⟨?_,(Complex.abs_re_le_norm _).trans k,?_,?_⟩
  · simpa [C] using (Complex.abs_re_le_norm (K p-1)).trans h
  · simpa [S] using (Complex.abs_im_le_norm (K p-1)).trans h
  · apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul]
    exact (mul_le_mul k h (norm_nonneg _) (by norm_num)).trans (by norm_num)

variable {a b : ℝ} (D : ClosedMaterial a b) (ab : a < b)
variable (per : D.period = PhysicalModes.period) (start : D.position a = curve)

include per start in
private theorem launch_deriv (x : ℝ) : deriv (launchPhase D ab) x =
    C (materialPhase D ab x) * (rawSlope (launchLabel D ab x) * metricFactor (materialPhase D ab x)) :=
  ((corrected_derivative negative_mean_small _).comp x (materialPhase_derivative D ab per start x)).deriv

include per start in
private theorem launch_second (x : ℝ) :
    let p := materialPhase D ab x
    let u := rawSlope (launchLabel D ab x)
    let v := rawSecond (launchLabel D ab x)
    let m := metricFactor p
    deriv (deriv (launchPhase D ab)) x = m^2 * ((B p + C p*S p)*u^2 + C p*v) := by
  dsimp only
  rw [show deriv (launchPhase D ab) = _ from funext (launch_deriv D ab per start)]
  have l := launchLabel_density D ab per start x
  have phase := materialPhase_derivative D ab per start x
  have dc := (dC _).comp x phase
  have du := (slope_deriv _).comp x l
  have dm := (inverseDensity_derivative negative_mean_small (launchRadius/8) _).comp x phase
  have d := dc.mul (du.mul dm)
  apply d.deriv.trans
  simp only [Pi.mul_apply,Function.comp_apply]
  unfold metricFactor S
  ring

include per start in
/-- Uniform second spatial derivative error after the exact closure and arclength corrections. -/
theorem launch_phase_second_error {x : ℝ} (hx : x ∈ Icc 0 PhysicalModes.period) :
    |deriv (deriv (launchPhase D ab)) x - deriv (deriv initialAngle) x| ≤ 1/(10:ℝ)^23 := by
  let y := launchLabel D ab x
  let p := materialPhase D ab x
  let m := metricFactor p
  let u := rawSlope y
  let v := rawSecond y
  obtain ⟨_,_,rate,shift⟩ := certified_initial_metric D ab per start x
  have dm : |m-1| ≤ 3/(10:ℝ)^33 := by
    dsimp only [m,p]
    rw [←(launchLabel_density D ab per start x).deriv]
    exact rate.trans (by norm_num)
  have mabs : |m| ≤ 2 := abs_le.mpr ⟨by linarith only [(abs_le.mp dm).1],by linarith only [(abs_le.mp dm).2]⟩
  have plus : |m+1| ≤ 3 := by
    have h := abs_add_le m 1
    rw [abs_one] at h
    linarith only [h,mabs]
  have pu : |x| ≤ 7 := by
    rw [abs_of_nonneg hx.1]
    apply hx.2.trans
    unfold PhysicalModes.period
    linarith only [Real.pi_lt_d4]
  have dy : |y-x| ≤ 21/(10:ℝ)^33 := by
    change |y-x|≤_ at shift
    linarith only [shift,pu]
  obtain ⟨c1,c,s,b1⟩ := bounds p
  have hcs : |C p*S p| ≤ 2*(2/(10:ℝ)^33) := by
    rw [abs_mul]
    exact mul_le_mul c s (abs_nonneg _) (by norm_num)
  have t : |B p+C p*S p| ≤ 8/(10:ℝ)^33 := by
    linarith only [abs_add_le (B p) (C p*S p),b1,hcs]
  have m2 : |m^2| ≤ 4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) mabs 2).trans (by norm_num)
  have u2 : |u^2| ≤ 1440000 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (slope_bound y) 2).trans (by norm_num)
  have one : |m^2*(B p+C p*S p)*u^2| ≤ 4*(8/(10:ℝ)^33)*1440000 := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul m2 t (abs_nonneg _) (by norm_num)) u2 (abs_nonneg _) (by positivity)
  have sub : |m^2-1| ≤ 9/(10:ℝ)^33 := by
    rw [show m^2-1=(m-1)*(m+1) by ring,abs_mul]
    exact (mul_le_mul dm plus (abs_nonneg _) (by positivity)).trans (by norm_num)
  have scale : |m^2*C p-1| ≤ 20/(10:ℝ)^33 := by
    have h : |(m^2-1)*C p| ≤ (9/(10:ℝ)^33)*2 := by
      rw [abs_mul]
      exact mul_le_mul sub c (abs_nonneg _) (by positivity)
    rw [show m^2*C p-1=(m^2-1)*C p+(C p-1) by ring]
    linarith only [abs_add_le ((m^2-1)*C p) (C p-1),h,c1]
  have two : |(m^2*C p-1)*v| ≤ (20/(10:ℝ)^33)*250000 := by
    rw [abs_mul]
    exact mul_le_mul scale (second_bound y) (abs_nonneg _) (by positivity)
  have three : |v-rawSecond x| ≤ 70000000*(21/(10:ℝ)^33) :=
    (second_lipschitz y x).trans (mul_le_mul_of_nonneg_left dy (by norm_num))
  rw [launch_second D ab per start x,show deriv initialAngle=rawSlope from funext (fun z=>(angle_deriv z).deriv),
    (slope_deriv x).deriv]
  change |m^2*((B p+C p*S p)*u^2+C p*v)-rawSecond x| ≤ _
  rw [show m^2*((B p+C p*S p)*u^2+C p*v)-rawSecond x =
    m^2*(B p+C p*S p)*u^2+(m^2*C p-1)*v+(v-rawSecond x) by ring]
  linarith only [abs_add_le (m^2*(B p+C p*S p)*u^2+(m^2*C p-1)*v) (v-rawSecond x),
    abs_add_le (m^2*(B p+C p*S p)*u^2) ((m^2*C p-1)*v),one,two,three]

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.launch_phase_second_error

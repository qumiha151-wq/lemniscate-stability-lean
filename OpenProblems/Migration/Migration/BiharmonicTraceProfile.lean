import Migration.BiharmonicUnimodal

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.BiharmonicCircle

def traceProfile (d : ℕ) (t x : ℝ) := x^d * Real.exp (-(2*t)*x^4)
def peakAt (d : ℕ) (t : ℝ) := ((d:ℝ)/(8*t))^((1:ℝ)/4)
def peakFactor (d : ℕ) := ((d:ℝ)/8)^((d:ℝ)/4)*Real.exp (-(d:ℝ)/4)
def traceExponent (d : ℕ) := ((d:ℝ)+1)/4

theorem peakAt_nonneg (d : ℕ) {t : ℝ} (ht : 0<t) : 0≤peakAt d t := by unfold peakAt; positivity

theorem peakAt_fourth (d : ℕ) {t : ℝ} (ht : 0<t) : (peakAt d t)^4=(d:ℝ)/(8*t) := by
  unfold peakAt
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  norm_num

private theorem profile_deriv (d : ℕ) (t x : ℝ) :
    x*deriv (traceProfile d t) x=traceProfile d t x*((d:ℝ)-8*t*x^4) := by
  unfold traceProfile
  have h:=((hasDerivAt_pow d x).mul (((hasDerivAt_pow 4 x).const_mul (-(2*t))).exp)).deriv
  change deriv (fun y:ℝ=>y^d*Real.exp (-(2*t)*y^4)) x=_ at h
  rw [h]
  cases d with
  | zero => norm_num; ring
  | succ n => simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem profile_unimodal (d : ℕ) {t : ℝ} (ht : 0<t) :
    MonotoneOn (traceProfile d t) (Icc 0 (peakAt d t)) ∧ AntitoneOn (traceProfile d t) (Ici (peakAt d t)) := by
  have diff : Differentiable ℝ (traceProfile d t) := by unfold traceProfile; fun_prop
  have hpeak : (8*t)*(peakAt d t)^4=d := by rw [peakAt_fourth d ht]; field_simp
  have pos (x : ℝ) (hx:0≤x) : 0≤traceProfile d t x := by unfold traceProfile; positivity
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Icc ..) diff.continuous.continuousOn diff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 4) (by positivity : 0≤8*t)
    have a := mul_nonneg (pos x hx.1.le) (show 0≤(d:ℝ)-8*t*x^4 by linarith only [q,hpeak])
    rw [←profile_deriv] at a
    exact nonneg_of_mul_nonneg_right a hx.1
  · apply antitoneOn_of_deriv_nonpos (convex_Ici _) diff.continuous.continuousOn diff.differentiableOn
    intro x hx
    rw [interior_Ici] at hx
    have hpn:=peakAt_nonneg d ht
    have xp := hpn.trans_lt hx
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpn hx.le 4) (by positivity : 0≤8*t)
    have a := mul_nonpos_of_nonneg_of_nonpos (pos x xp.le) (show (d:ℝ)-8*t*x^4≤0 by linarith only [q,hpeak])
    rw [←profile_deriv] at a
    exact nonpos_of_mul_nonpos_right a xp

theorem profile_peak (d : ℕ) {t : ℝ} (ht : 0<t) :
    traceProfile d t (peakAt d t)=peakFactor d*t^(-(d:ℝ)/4) := by
  unfold traceProfile
  rw [peakAt_fourth d ht, show -(2*t)*((d:ℝ)/(8*t))= -(d:ℝ)/4 by field_simp; ring]
  unfold peakAt peakFactor
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),show (1:ℝ)/4*d=(d:ℝ)/4 by ring,
    show (d:ℝ)/(8*t)=((d:ℝ)/8)/t by ring, Real.div_rpow (by positivity) ht.le,
    show -(d:ℝ)/4= -((d:ℝ)/4) by ring,Real.rpow_neg ht.le]
  ring

end MigrationGeometry.BiharmonicCircle
#print axioms MigrationGeometry.BiharmonicCircle.profile_unimodal

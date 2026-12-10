import LengthGrowth.IntervalL2
import LengthGrowth.ActualFlow.PeriodicIntegration
import LengthGrowth.ActualFlow.SpatialPeriodicity

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace LengthGrowth.ActualFlow.CurvatureTest

/-- Signed truncation at height R. -/
def clip (R a : ℝ) := max (-R) (min R a)

/-- Continuous cubic tail, supported where the truncation changes a. -/
def excess (R a : ℝ) := |a| * max (a^2-R^2) 0

private theorem pointwise {a b R : ℝ} (hr : 2≤R) (hb : |b|≤R) :
    2*a^2-1 ≤ a^3*b+R^2*|a*(clip R a-b)|+2*R*excess R a := by
  have rp : 0≤R := by linarith
  have cc : |clip R a|≤R := abs_le.mpr ⟨le_max_left ..,
    max_le (by linarith) (min_le_left _ _)⟩
  have dd : |clip R a-b|≤2*R := (abs_sub _ _).trans (by linarith)
  have basic : 2*a^2-1≤a^3*clip R a := by
    rcases lt_or_ge a (-R) with hs | hs
    · have le : a≤R := by linarith
      rw [clip,min_eq_right le,max_eq_left hs.le]
      have ha : 2≤(-a)*R := by nlinarith [mul_nonneg (show 0≤-a-1 by linarith) rp]
      nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
    · rcases le_or_gt a R with lo | hi
      · rw [clip,min_eq_right lo,max_eq_right hs]
        nlinarith only [sq_nonneg (a^2-1)]
      · rw [clip,min_eq_left hi.le,max_eq_right (by linarith : -R≤R)]
        have ha : 2≤a*R := by nlinarith [mul_nonneg (show 0≤a-1 by linarith) rp]
        nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  have non : 0≤excess R a := mul_nonneg (abs_nonneg _) (le_max_right ..)
  have cub : |a|^3 ≤ R^2*|a|+excess R a := by
    have h:=mul_le_mul_of_nonneg_left (le_max_left (a^2-R^2) 0) (abs_nonneg a)
    rw [pow_succ, sq_abs]
    dsimp [excess]
    linarith
  have changeTest : a^3*(clip R a-b)≤|a|^3*|clip R a-b| := by
    rw [←abs_pow,←abs_mul]
    exact le_abs_self _
  rw [abs_mul]
  nlinarith only [basic,changeTest,mul_le_mul_of_nonneg_right cub (abs_nonneg (clip R a-b)),
    mul_le_mul_of_nonneg_left dd non]

/-- A bounded continuous test recovers the unit RMS mass of the cubic term.
The explicit error is the L² test mismatch and one continuous cubic tail. -/
theorem cubic_pairing {u v : ℝ→ℝ} {R : ℝ} (hu : Continuous u) (hv : Continuous v)
    (hr : 2≤R) (bound : ∀x∈Icc (0:ℝ) 1, |v x|≤R)
    (unit : (∫x in (0:ℝ)..1,u x^2)=1) :
    1≤(∫x in (0:ℝ)..1,u x^3*v x) +
      R^2*Real.sqrt (∫x in (0:ℝ)..1,(clip R (u x)-v x)^2) +
      2*R*(∫x in (0:ℝ)..1,excess R (u x)) := by
  let d := fun x => clip R (u x)-v x
  have cd : Continuous d := (continuous_const.max (continuous_const.min hu)).sub hv
  let g := fun x => u x^3*v x
  let j := fun x => R^2*|u x*d x|
  let p := fun x => 2*R*excess R (u x)
  have cg : Continuous g := (hu.pow 3).mul hv
  have cj : Continuous j := (hu.mul cd).abs.const_mul _
  have ce : Continuous (fun x => excess R (u x)) := hu.abs.mul (((hu.pow 2).sub continuous_const).max continuous_const)
  have cp : Continuous p := ce.const_mul _
  have h := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun x=>2*u x^2-1) (g:=fun x=>g x+j x+p x) zero_le_one
    ((((hu.pow 2).const_mul _).sub continuous_const).intervalIntegrable ..)
    (((cg.add cj).add cp).intervalIntegrable ..) (fun x hx=>pointwise hr (bound x hx))
  rw [intervalIntegral.integral_sub (f:=fun x=>2*u x^2) (g:=fun _ : ℝ=>(1:ℝ)) (((hu.pow 2).const_mul _).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_add (f:=fun x=>g x+j x) (g:=p) ((cg.add cj).intervalIntegrable ..) (cp.intervalIntegrable ..),
    intervalIntegral.integral_add (f:=g) (g:=j) (cg.intervalIntegrable ..) (cj.intervalIntegrable ..)] at h
  dsimp only [g,j,p] at h
  simp only [intervalIntegral.integral_const_mul,unit,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one] at h
  have cs:=LengthGrowth.interval_integral_abs_mul_le hu cd (show (0:ℝ)≤1 by norm_num)
  rw [unit,Real.sqrt_one,one_mul] at cs
  change 1≤_+R^2*Real.sqrt (∫x in (0:ℝ)..1,(d x)^2)+_
  linarith only [h,mul_le_mul_of_nonneg_left cs (sq_nonneg R)]

private theorem abs_pairing {u v : ℝ→ℝ} (hu : Continuous u) (hv : Continuous v) :
    |∫x in (0:ℝ)..1,u x*v x|≤
    Real.sqrt (∫x in (0:ℝ)..1,u x^2)*Real.sqrt (∫x in (0:ℝ)..1,v x^2) :=
  (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (LengthGrowth.interval_integral_abs_mul_le hu hv zero_le_one)

private theorem clip_contraction (R a b : ℝ) : |clip R a-clip R b|≤|a-b| := by
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]

/-- The symmetric cubic translation form costs a squared L² increment at
every shift. Its bound holds before averaging the shifts against a kernel. -/
theorem cubic_translation {u : ℝ→ℝ} (hu : Continuous u) (R y : ℝ) (hr : 0≤R) :
    (∫x in (0:ℝ)..1,
      ((clip R (u (x+y)))^3-(clip R (u x))^3)*(clip R (u (x+y))-clip R (u x))) ≤
      3*R^2*(∫x in (0:ℝ)..1,(u (x+y)-u x)^2) := by
  let z := fun x=>clip R (u x)
  have cz : Continuous z := continuous_const.max (continuous_const.min hu)
  have shift : Continuous (fun x:ℝ=>x+y) := continuous_id.add continuous_const
  have cu := (hu.comp shift).sub hu
  have cd := (cz.comp shift).sub cz
  have cub := ((cz.comp shift).pow 3).sub (cz.pow 3)
  have bounds (a:ℝ) : |clip R a|≤R := abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left _ _)⟩
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (μ:=volume) zero_le_one ((cub.mul cd).intervalIntegrable ..)
    (((cu.pow 2).const_mul _).intervalIntegrable ..)
  intro x _
  let a:=z (x+y)
  let b:=z x
  have aa:=abs_le.mp (bounds (u (x+y)))
  have bb:=abs_le.mp (bounds (u x))
  change -R≤a ∧ a≤R at aa
  change -R≤b ∧ b≤R at bb
  have sa : a^2≤R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr aa.2) (by linarith only [aa.1] : 0≤R+a)]
  have sb : b^2≤R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr bb.2) (by linarith only [bb.1] : 0≤R+b)]
  have coef : a^2+a*b+b^2≤3*R^2 := by nlinarith only [sa,sb,sq_nonneg (a-b)]
  have con:=pow_le_pow_left₀ (abs_nonneg _) (clip_contraction R (u (x+y)) (u x)) 2
  simp only [sq_abs] at con
  change (a-b)^2≤(u (x+y)-u x)^2 at con
  change (a^3-b^3)*(a-b)≤3*R^2*(u (x+y)-u x)^2
  linarith only [mul_le_mul_of_nonneg_right coef (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_left con (by positivity : 0≤3*R^2)]

/-- The actual periodic elastic-force pairing with any smooth bounded test.
All four errors are norms or integrals of the supplied functions. -/
theorem force_pairing {u v : ℝ→ℝ} {q R : ℝ} (hq : 0<q) (hr : 2≤R)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : Function.Periodic u 1) (pv : Function.Periodic v 1)
    (unit : (∫x in (0:ℝ)..1,u x^2)=1)
    (bound : ∀x∈Icc (0:ℝ) 1, |v x|≤R) :
    1/2 ≤ Real.sqrt (∫x in (0:ℝ)..1,((1/q^2)*deriv (deriv u) x+u x^3/2)^2)*
      Real.sqrt (∫x in (0:ℝ)..1,v x^2) +
      (1/q^2)*Real.sqrt (∫x in (0:ℝ)..1,(deriv (deriv v) x)^2) +
      (R^2/2)*Real.sqrt (∫x in (0:ℝ)..1,(clip R (u x)-v x)^2) +
      R*(∫x in (0:ℝ)..1,excess R (u x)) := by
  let w := fun x => (1/q^2)*deriv (deriv u) x+u x^3/2
  have du := (contDiff_infty_iff_deriv.mp hu).2
  have dv := (contDiff_infty_iff_deriv.mp hv).2
  have cu := (contDiff_infty_iff_deriv.mp du).2.continuous
  have cv := (contDiff_infty_iff_deriv.mp dv).2.continuous
  have cw : Continuous w := (cu.const_mul _).add ((hu.continuous.pow 3).div_const _)
  have ib1 := periodic_mul_integration_by_parts hu dv pu (actual_deriv_periodic pv (hv.differentiable (by simp)))
  have ib2 := periodic_mul_integration_by_parts du hv (actual_deriv_periodic pu (hu.differentiable (by simp))) pv
  have ib : (∫x in (0:ℝ)..1,deriv (deriv u) x*v x) =
      (∫x in (0:ℝ)..1,u x*deriv (deriv v) x) := by linarith only [ib1,ib2]
  have lin := abs_pairing hu.continuous cv
  rw [unit,Real.sqrt_one,one_mul] at lin
  have lf := neg_le_of_abs_le lin
  have wf := (le_abs_self _).trans (abs_pairing cw hv.continuous)
  have cubic := cubic_pairing hu.continuous hv.continuous hr bound unit
  have idw : (∫x in (0:ℝ)..1,w x*v x) =
      (1/q^2)*(∫x in (0:ℝ)..1,u x*deriv (deriv v) x) +
      (1/2)*(∫x in (0:ℝ)..1,u x^3*v x) := by
    unfold w
    simp_rw [show ∀a b d : ℝ, ((1/q^2)*a+b^3/2)*d=(1/q^2)*(a*d)+(1/2)*(b^3*d) by intros;ring]
    rw [intervalIntegral.integral_add (f:=fun x=>(1/q^2)*(deriv (deriv u) x*v x))
      (g:=fun x=>(1/2:ℝ)*(u x^3*v x)) (((cu.mul hv.continuous).const_mul _).intervalIntegrable ..)
      ((((hu.continuous.pow 3).mul hv.continuous).const_mul _).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ib]
  change 1/2 ≤ Real.sqrt (∫x in (0:ℝ)..1,w x^2)*_+_+_+_
  linarith only [cubic,wf,idw,mul_le_mul_of_nonneg_left lf (by positivity : 0≤1/q^2)]

end LengthGrowth.ActualFlow.CurvatureTest
#print axioms LengthGrowth.ActualFlow.CurvatureTest.cubic_pairing
#print axioms LengthGrowth.ActualFlow.CurvatureTest.cubic_translation
#print axioms LengthGrowth.ActualFlow.CurvatureTest.force_pairing

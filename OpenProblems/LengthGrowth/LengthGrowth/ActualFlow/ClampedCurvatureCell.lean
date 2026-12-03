import LengthGrowth.ActualFlow.LocalIndexEstimates
import LengthGrowth.IntervalL2

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow.RectangularSpectrum

theorem clamped_amplitude_sq {v j q : ℝ → ℝ} {a b : ℝ}
    (dv : ∀t,HasDerivAt v (j t) t) (dj : ∀t,HasDerivAt j (q t) t)
    (cq : Continuous q) (v0 : v a=0) (j0 : j a=0) {s : ℝ} (hs : s∈Icc a b) :
    v s^2≤(b-a)^3/3*(∫t in a..b,(q t)^2) := by
  let w : ℝ → ℝ := fun t=>s-t
  have cw : Continuous w := continuous_const.sub continuous_id
  have d (t : ℝ) : HasDerivAt (fun x=>v x+(s-x)*j x) (w t*q t) t := by
    convert! (dv t).add (((hasDerivAt_const t s).sub (hasDerivAt_id t)).mul (dj t)) using 1
    dsimp [w]
    ring
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=s)
    (fun t _=>d t) ((cw.mul cq).intervalIntegrable _ _)
  simp only [sub_self,zero_mul,add_zero,j0,mul_zero,v0,sub_zero] at e
  have cs:=LengthGrowth.interval_integral_mul_sq_le cw cq hs.1
  rw [e] at cs
  have dw (t : ℝ) : HasDerivAt (fun x=> -(s-x)^3/3) (w t^2) t := by
    convert! ((((hasDerivAt_const t s).sub (hasDerivAt_id t)).pow 3).neg.div_const 3) using 1
    dsimp [w]
    ring
  have ee:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=s)
    (fun t _=>dw t) ((cw.pow 2).intervalIntegrable _ _)
  rw [ee] at cs
  have wh : (s-a)^3/3≤(b-a)^3/3 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs.1) (by linarith [hs.2]) _) (by norm_num)
  have ih:=intervalIntegral.integral_mono_interval (μ:=volume) (a:=a) (b:=s) (c:=a) (d:=b)
    le_rfl hs.1 hs.2 (Filter.Eventually.of_forall (fun t=>sq_nonneg (q t)))
    ((cq.pow 2).intervalIntegrable a b)
  have iz:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) hs.1 (fun t=>sq_nonneg (q t))
  have wz : 0≤(b-a)^3/3 := by positivity [sub_nonneg.mpr (hs.1.trans hs.2)]
  norm_num at cs
  exact (show v s^2≤(s-a)^3/3*(∫t in a..s,(q t)^2) by linarith only [cs]).trans
    (mul_le_mul wh ih iz wz)

theorem clamped_small_curvature {v j q k : ℝ → ℝ} {a b K : ℝ} (ab : a≤b)
    (dv : ∀t,HasDerivAt v (j t) t) (dj : ∀t,HasDerivAt j (q t) t)
    (cq : Continuous q) (ck : Continuous k) (v0 : v a=0) (j0 : j a=0)
    (K0 : 0≤K) (bound : ∀t∈Icc a b,|k t|≤K) (small : (b-a)*K≤1/2) :
    0≤∫t in a..b,(q t)^2/2-7/2*(k t)^4*(v t)^2 := by
  let M:=∫t in a..b,(q t)^2
  have M0 : 0≤M:=intervalIntegral.integral_nonneg_of_forall ab (fun t=>sq_nonneg (q t))
  have h0:=sub_nonneg.mpr ab
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun t=>(dv t).continuousAt)
  let B:=K^4*((b-a)^3/3*M)
  have pt (t : ℝ) (ht : t∈Icc a b) : (k t)^4*(v t)^2≤B := by
    have bb:=pow_le_pow_left₀ (abs_nonneg (k t)) (bound _ ht) 4
    rw [(show Even 4 by decide).pow_abs] at bb
    exact mul_le_mul bb (clamped_amplitude_sq dv dj cq v0 j0 ht) (sq_nonneg _) (pow_nonneg K0 _)
  have aux:=intervalIntegral.integral_mono_on (μ:=volume) ab
    (((ck.pow 4).mul (cv.pow 2)).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) pt
  rw [intervalIntegral.integral_const,smul_eq_mul] at aux
  have fourth:=pow_le_pow_left₀ (mul_nonneg h0 K0) small 4
  have poly : (b-a)*B≤M/48 := by
    dsimp [B]
    nlinarith only [mul_nonneg (sub_nonneg.mpr fourth) M0]
  have ip:=(aux.trans poly)
  rw [show (fun t=>(q t)^2/2-7/2*(k t)^4*(v t)^2)=
      fun t=>(1/2:ℝ)*(q t)^2-(7/2)*((k t)^4*(v t)^2) by funext t;ring,
    intervalIntegral.integral_sub (f:=fun t=>(1/2:ℝ)*(q t)^2)
      (g:=fun t=>(7/2:ℝ)*((k t)^4*(v t)^2)) (((cq.pow 2).const_mul _).intervalIntegrable _ _)
      ((((ck.pow 4).mul (cv.pow 2)).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change 0≤(1/2:ℝ)*M-7/2*_
  change (∫t in a..b, k t^4*v t^2)≤M/48 at ip
  linarith only [ip,M0]

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.clamped_amplitude_sq
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.clamped_small_curvature

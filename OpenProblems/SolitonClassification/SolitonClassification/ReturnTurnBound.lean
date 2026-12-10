import SolitonClassification.ZeroTurnCalibration

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

/-- Endpoint turning gives a quantitative bending bound for every returning
arc, without a monotonicity or simplicity hypothesis. -/
theorem return_turn_bending (c:ClosedFrenetCurve) {l r:ℝ} (lr:l≤r)
    (close:c.curve r=c.curve l) :
    32*(Real.sin ((∫s in l..r,c.curvature s)/4))^2≤(r-l)*(∫s in l..r,c.curvature s^2) := by
  let θ:=fun s=>∫u in l..s,c.curvature u
  let m:=θ r/2
  let f:=fun s=>θ s-m
  have dt (s:ℝ) : HasDerivAt θ (c.curvature s) s := intervalIntegral.integral_hasDerivAt_right
    (c.curvature_continuous.intervalIntegrable ..) (c.curvature_continuous.stronglyMeasurableAtFilter _ _)
    c.curvature_continuous.continuousAt
  have df (s:ℝ) : HasDerivAt f (c.curvature s) s := (dt s).sub_const m
  have cf:=continuous_iff_continuousAt.mpr (fun s=>(df s).continuousAt)
  let T:=fun s=>Complex.exp ((f s:ℂ)*Complex.I)
  have cT:Continuous T:=by dsimp only [T];fun_prop
  let A:=Complex.exp ((m:ℂ)*Complex.I)*c.tangent l
  have An:A≠0:=by
    apply mul_ne_zero (Complex.exp_ne_zero _)
    intro h
    have n:=c.tangent_unit l
    simp [h] at n
  have rel (s:ℝ) : T s*A=c.tangent s := by
    rw [c.tangent_eq_exp_integral_curvature l s]
    dsimp only [T,A,f]
    rw [←mul_assoc,←Complex.exp_add];push_cast;congr 2;ring
  have tz:(∫s in l..r,T s)=0 := by
    apply mul_right_cancel₀ An
    rw [zero_mul,←intervalIntegral.integral_mul_const]
    simp_rw [rel]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>c.curve_deriv s)
      (c.tangent_continuous.intervalIntegrable ..),close,sub_self]
  have re (s:ℝ) : Complex.reCLM (T s)=Real.cos (f s) := by simp [T,Complex.exp_re,Complex.mul_im]
  have coszero:(∫s in l..r,Real.cos (f s))=0 := by
    simp_rw [←re]
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (cT.intervalIntegrable ..),tz,map_zero]
  let w:=fun s=>Real.cos (f s/2)
  have cw:Continuous w:=Real.continuous_cos.comp (cf.div_const _)
  have mass : (∫s in l..r,w s^2)=(r-l)/2 := by
    have identity (s:ℝ) : w s^2=(1+Real.cos (f s))/2 := by
      simp only [w,Real.cos_sq]
      rw [show 2*(f s/2)=f s by ring]
      ring
    simp_rw [identity]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (f:=fun _=>1) (g:=fun s=>Real.cos (f s))
      intervalIntegrable_const ((Real.continuous_cos.comp cf).intervalIntegrable ..),
      intervalIntegral.integral_const,smul_eq_mul,mul_one,coszero,add_zero]
  have d (s:ℝ) : HasDerivAt (fun u=>2*Real.sin (f u/2)) (c.curvature s*w s) s := by
    apply (((df s).div_const 2).sin.const_mul 2).congr_deriv;dsimp only [w];ring
  have paired: (∫s in l..r,c.curvature s*w s)=4*Real.sin (θ r/4) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>d s)
      ((c.curvature_continuous.mul cw).intervalIntegrable ..)]
    have left:f l/2= -(θ r/4):=by dsimp only [f,m,θ];rw [intervalIntegral.integral_same];ring
    have right:f r/2=θ r/4:=by dsimp only [f,m];ring
    rw [left,right,Real.sin_neg];ring
  have cs:=interval_integral_mul_sq_le c.curvature_continuous cw lr
  rw [paired,mass] at cs
  change 32*Real.sin (θ r/4)^2≤_
  nlinarith only [cs]

theorem two_return_turn_bending (c:ClosedFrenetCurve) {l z r:ℝ} (lz:l<z) (zr:z<r)
    (c₁:c.curve z=c.curve l) (c₂:c.curve r=c.curve z) (zero:(∫s in l..r,c.curvature s)=0) :
    128*(Real.sin ((∫s in l..z,c.curvature s)/4))^2≤(r-l)*(∫s in l..r,c.curvature s^2) := by
  let S:=32*(Real.sin ((∫s in l..z,c.curvature s)/4))^2
  let x:=z-l
  let y:=r-z
  let p:=∫s in l..z,c.curvature s^2
  let q:=∫s in z..r,c.curvature s^2
  have hx:0<x:=sub_pos.mpr lz
  have hy:0<y:=sub_pos.mpr zr
  have ns:0≤S:=by dsimp only [S];positivity
  have a:S≤x*p:=c.return_turn_bending lz.le c₁
  have b:=c.return_turn_bending zr.le c₂
  have comb:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.curvature_continuous.intervalIntegrable l z)
    (c.curvature_continuous.intervalIntegrable z r)
  rw [zero] at comb
  rw [show (∫s in z..r,c.curvature s)/4= -((∫s in l..z,c.curvature s)/4) by linarith only [comb],
    Real.sin_neg,neg_sq] at b
  change S≤y*q at b
  have lb : S/x+S/y≤p+q := add_le_add ((div_le_iff₀ hx).mpr (by simpa only [mul_comm p x] using a))
    ((div_le_iff₀ hy).mpr (by simpa only [mul_comm q y] using b))
  have lower:4*S≤(x+y)*(S/x+S/y) := by
    field_simp [hx,hy]
    nlinarith only [mul_nonneg ns (sq_nonneg (x-y))]
  have h:=lower.trans (mul_le_mul_of_nonneg_left lb (add_pos hx hy).le)
  rw [show r-l=x+y by dsimp only [x,y];ring,←intervalIntegral.integral_add_adjacent_intervals
    (f:=fun s=>c.curvature s^2) ((c.curvature_continuous.pow 2).intervalIntegrable l z)
    ((c.curvature_continuous.pow 2).intervalIntegrable z r)]
  dsimp only [S,p,q] at h
  linarith only [h]

theorem two_return_corner_bound (c:ClosedFrenetCurve) {l z r β:ℝ} (lz:l<z) (zr:z<r)
    (c₁:c.curve z=c.curve l) (c₂:c.curve r=c.curve z) (zero:(∫s in l..r,c.curvature s)=0)
    (cap:(r-l)*(∫s in l..r,c.curvature s^2)≤36*Real.pi) (hβ:0≤β)
    (turn:|(∫s in l..z,c.curvature s)|+β=2*Real.pi) : 139/100<β := by
  let τ:=∫s in l..z,c.curvature s
  have e:128*Real.sin (τ/4)^2≤36*Real.pi := (c.two_return_turn_bending lz zr c₁ c₂ zero).trans cap
  have rel:=Real.cos_two_mul (τ/4)
  rw [show 2*(τ/4)=τ/2 by ring] at rel
  have trig:=Real.sin_sq_add_cos_sq (τ/4)
  have capcos : -Real.cos (τ/2) ≤ 9*Real.pi/16-1 := by nlinarith only [e,rel,trig]
  have id : β/2=Real.pi-|τ/2| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change |τ|+β=2*Real.pi at turn
    linarith only [turn]
  have b:Real.cos (β/2) ≤ 9*Real.pi/16-1 := by rw [id,Real.cos_pi_sub,Real.cos_abs];exact capcos
  have low : (9849/10000:ℝ)≤Real.cos (139/800) := by
    have h:=Real.one_sub_sq_div_two_le_cos (x:=(139/800:ℝ))
    linarith only [h]
  have stronger (u v:ℝ) (hu:0≤u) (h:u≤Real.cos v) : 2*u^2-1≤Real.cos (2*v) := by
    rw [Real.cos_two_mul]
    nlinarith only [pow_le_pow_left₀ hu h 2]
  have mid:(94005/100000:ℝ)≤Real.cos (139/400) := by
    have k:=stronger _ _ (by norm_num) low
    norm_num at k
    linarith only [k]
  have high:(7673/10000:ℝ)≤Real.cos (139/200) := by
    have k:=stronger _ _ (by norm_num) mid
    norm_num at k
    linarith only [k]
  by_contra! h
  have anti:=Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤β/2 by linarith)
    (show 139/200≤Real.pi by linarith only [Real.pi_gt_three]) (show β/2≤139/200 by linarith only [h])
  linarith only [high,anti,b,Real.pi_lt_d4]

end ClosedSimilarity.LowBending.ClosedFrenetCurve
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.two_return_turn_bending
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.two_return_corner_bound

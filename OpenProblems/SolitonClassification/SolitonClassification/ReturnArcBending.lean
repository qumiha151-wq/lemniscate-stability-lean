import SolitonClassification.ZeroTurnCircleRigidity

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

private theorem antipodal_variation {g h : ℝ→ℝ} {l r z : ℝ}
    (ends : g r= -g l) (dg : ∀s,HasDerivAt g (h s) s) (ch : Continuous h)
    (hz : z∈Icc l r) : 2*|g z| ≤ ∫s in l..r,|h s| := by
  have seg (u v : ℝ) (uv : u≤v) : |g v-g u|≤∫s in u..v,|h s| := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dg s) (ch.intervalIntegrable ..)]
    exact intervalIntegral.abs_integral_le_integral_abs uv
  have a := seg l z hz.1
  have b := seg z r hz.2
  rw [abs_sub_comm (g r)] at b
  have tri := abs_add_le (g z-g l) (g z-g r)
  rw [show g z-g l+(g z-g r)=2*g z by rw [ends];ring,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at tri
  have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (ch.abs.intervalIntegrable l z) (ch.abs.intervalIntegrable z r)
  linarith only [a,b,tri,j]

private theorem action_gt {a : ℝ} (ha : Real.pi/2<a) (hπ : a<Real.pi) :
    112*(-Real.cos a)<16*(zeroTurnAction a)^2 := by
  have ap : 0<a := by linarith [Real.pi_pos]
  let m := Real.sin (a/2)^2
  have ca : Real.cos a=1-2*m := by
    have eq := Real.cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at eq
    dsimp only [m]
    nlinarith only [eq,Real.sin_sq_add_cos_sq (a/2)]
  have cn := Real.cos_neg_of_pi_div_two_lt_of_lt ha (by linarith [Real.pi_pos])
  have hm : 1/2<m := by linarith only [cn,ca]
  have h1 : m<1 := by
    have cp := Real.cos_pos_of_mem_Ioo (x:=a/2) ⟨by linarith [Real.pi_pos],by linarith⟩
    dsimp only [m]
    nlinarith only [sq_pos_of_pos cp,Real.sin_sq_add_cos_sq (a/2)]
  have bound := ZeroTurnScalar.ellipticIntegral_strict hm h1
  have arc : zeroTurnAction a=(2*Real.sqrt 2*m)*ZeroTurnScalar.ellipticIntegral m :=
    ClosedSimilarity.ZeroTurnCalibration.half_angle_substitution ap hπ
  have sqr : 16*(zeroTurnAction a)^2=128*(m*ZeroTurnScalar.ellipticIntegral m)^2 := by
    rw [arc]
    ring_nf
    norm_num
    ring
  rw [sqr,ca]
  linarith only [bound]

/-- A segment returning to the same point, with unrestricted endpoint tangents,
has normalized bending above 28. -/
theorem return_arc_bending_gt_28 (c : ClosedFrenetCurve) {l r : ℝ}
    (lr : l<r) (close : c.curve r=c.curve l) :
    28<(r-l)*(∫s in l..r,c.curvature s^2) := by
  let θ := fun x=>∫s in l..x,c.curvature s
  have dt (s : ℝ) : HasDerivAt θ (c.curvature s) s := intervalIntegral.integral_hasDerivAt_right
    (c.curvature_continuous.intervalIntegrable l s)
    c.curvature_continuous.stronglyMeasurable.stronglyMeasurableAtFilter c.curvature_continuous.continuousAt
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  let m := (θ l+θ r)/2
  let f := fun s=>θ s-m
  have cf : Continuous f := ct.sub continuous_const
  have df (s : ℝ) : HasDerivAt f (c.curvature s) s := (dt s).sub_const m
  have ends : f r= -f l := by dsimp only [f,m];ring
  obtain ⟨z,hz,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lr.le) cf.abs.continuousOn
  let a := |f z|
  have inside (s : ℝ) (hs : s∈Icc l r) : f s∈Icc (-a) a := abs_le.mp (mx hs)
  by_cases large : Real.pi≤a
  · have variation := antipodal_variation ends df c.curvature_continuous hz
    have cs := interval_integral_mul_sq_le (f:=fun _ : ℝ => (1:ℝ)) continuous_const c.curvature_continuous.abs lr.le
    simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,sq_abs] at cs
    have v : 2*Real.pi ≤ ∫s in l..r,|c.curvature s| := by
      dsimp only [a] at large
      linarith only [large,variation]
    have v2 := pow_le_pow_left₀ (show 0≤2*Real.pi by positivity) v 2
    nlinarith only [cs,v2,mul_pos (sub_pos.mpr Real.pi_gt_three) (show 0<Real.pi+3 by positivity)]
  have aπ := lt_of_not_ge large
  let T := fun s => Complex.exp ((f s:ℂ)*Complex.I)
  have cT : Continuous T := by dsimp only [T];fun_prop
  let A := Complex.exp ((m:ℂ)*Complex.I)*c.tangent l
  have An : A≠0 := by
    apply mul_ne_zero (Complex.exp_ne_zero _)
    intro h
    have n:=c.tangent_unit l
    simp [h] at n
  have rel (s : ℝ) : T s*A=c.tangent s := by
    rw [c.tangent_eq_exp_integral_curvature l s]
    dsimp only [T,A,f]
    rw [←mul_assoc,←Complex.exp_add]
    push_cast
    congr 2
    ring
  have tz : (∫s in l..r,T s)=0 := by
    apply mul_right_cancel₀ An
    rw [zero_mul,←intervalIntegral.integral_mul_const]
    simp_rw [rel]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>c.curve_deriv s)
      (c.tangent_continuous.intervalIntegrable ..),close,sub_self]
  have re (s : ℝ) : Complex.reCLM (T s)=Real.cos (f s) := by simp [T,Complex.exp_re,Complex.mul_im]
  have coszero : (∫s in l..r,Real.cos (f s))=0 := by
    simp_rw [←re]
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (cT.intervalIntegrable ..),tz,map_zero]
  have amin : Real.pi/2<a := by
    by_contra! h
    have hl : l∈Icc l r := left_mem_Icc.mpr lr.le
    have hr : r∈Icc l r := right_mem_Icc.mpr lr.le
    have cross : 0∈f '' Icc l r := by
      rcases le_total (f l) 0 with h|h
      · exact isPreconnected_Icc.intermediate_value hl hr cf.continuousOn ⟨h,by rw [ends];linarith⟩
      · exact isPreconnected_Icc.intermediate_value hr hl cf.continuousOn ⟨by rw [ends];linarith,h⟩
    obtain ⟨u,hu,f0⟩ := cross
    have co := Real.continuous_cos.comp cf
    have pos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _ : ℝ=>0) (g:=fun s=>Real.cos (f s)) lr continuous_const.continuousOn co.continuousOn
      (fun s hs=>Real.cos_nonneg_of_mem_Icc (by
        obtain ⟨left,right⟩ := inside s ⟨hs.1.le,hs.2⟩
        exact ⟨by linarith,by linarith⟩)) ⟨u,hu,by simp [f0]⟩
    simp only [intervalIntegral.integral_zero,coszero,lt_self_iff_false] at pos
  let w := fun u=>Real.sqrt (Real.cos u-Real.cos a)
  have cw : Continuous w := (Real.continuous_cos.sub continuous_const).sqrt
  let H := fun y => ∫u in (0:ℝ)..y,w u
  have odd (u : ℝ) : H (-u)= -H u := by
    have t := intervalIntegral.integral_comp_neg (a:=0) (b:=u) w
    simp only [neg_zero,w,Real.cos_neg] at t
    exact (intervalIntegral.integral_symm (-u) 0).trans (congrArg Neg.neg t.symm)
  have dh (s : ℝ) : HasDerivAt H (w s) s :=
    intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable ..)
      (cw.stronglyMeasurableAtFilter _ _) cw.continuousAt
  let b := fun s=>w (f s)*c.curvature s
  have cb : Continuous b := (cw.comp cf).mul c.curvature_continuous
  have variation := antipodal_variation (g:=H ∘ f) (h:=b)
    (by simp only [Function.comp_apply,ends,odd]) (fun s => (dh _).comp s (df s)) cb hz
  have mag : |H (f z)|=|zeroTurnAction a| := by
    rcases le_total 0 (f z) with pos|neg
    · have e : f z=a := (abs_of_nonneg pos).symm
      rw [e];rfl
    · have e : f z= -a := by dsimp only [a];rw [abs_of_nonpos neg,neg_neg]
      rw [e,odd,abs_neg];rfl
  have ident (s : ℝ) : |b s|=|c.curvature s| * w (f s) := by
    dsimp only [b,w]; rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)];ring
  simp only [Function.comp_apply,mag,ident] at variation
  have p2 := pow_le_pow_left₀ (show 0≤2*|zeroTurnAction a| by positivity) variation 2
  rw [mul_pow,sq_abs] at p2
  have cs := interval_integral_mul_sq_le c.curvature_continuous.abs (cw.comp cf) lr.le
  simp only [sq_abs,Function.comp_apply] at cs
  have valid (s : ℝ) (hs : s∈Icc l r) : 0≤Real.cos (f s)-Real.cos a := by
    rw [←Real.cos_abs]
    exact sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) aπ.le (abs_le.mpr (inside s hs)))
  have sqint : (∫s in l..r,(w (f s))^2)=(r-l)*(-Real.cos a) := by
    unfold w
    rw [intervalIntegral.integral_congr (g:=fun s=>Real.cos (f s)-Real.cos a)
      (fun s hs=>Real.sq_sqrt (valid s (by rwa [uIcc_of_le lr.le] at hs))),
      intervalIntegral.integral_sub (f:=fun s=>Real.cos (f s)) (g:=fun _=>Real.cos a)
        ((Real.continuous_cos.comp cf).intervalIntegrable ..) intervalIntegrable_const,
      coszero,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [sqint] at cs
  have sharp := action_gt amin aπ
  apply lt_of_mul_lt_mul_right (a:= -Real.cos a) _ (by
    have n := Real.cos_neg_of_pi_div_two_lt_of_lt amin (by linarith [Real.pi_pos])
    linarith)
  nlinarith only [sharp,cs,p2]

end ClosedSimilarity.LowBending.ClosedFrenetCurve

#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.return_arc_bending_gt_28

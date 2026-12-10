import SolitonClassification.SignedAngleDefect
noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve
private theorem defect_excursion {g b : ℝ→ℝ} {P x y : ℝ} (hp : g P=g 0)
    (dg : ∀s,HasDerivAt g (b s) s) (cb : Continuous b)
    (hx : x∈Icc 0 P) (hy : y∈Icc 0 P) :
    2*|g y-g x|≤∫s in (0:ℝ)..P,|b s| := by
  have seg (r t : ℝ) (rt : r≤t) : |g t-g r|≤∫s in r..t,|b s| := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dg s) (cb.intervalIntegrable ..)]
    exact intervalIntegral.abs_integral_le_integral_abs rt
  have ordered (r t : ℝ) (hr : 0≤r) (hrt : r≤t) (ht : t≤P) :
      2*|g t-g r|≤∫s in (0:ℝ)..P,|b s| := by
    have a := seg 0 r hr
    have b' := seg r t hrt
    have c := seg t P ht
    rw [hp] at c
    have l := abs_sub_le (g t) (g 0) (g r)
    rw [abs_sub_comm (g t) (g 0),abs_sub_comm (g 0) (g r)] at l
    have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cb.abs.intervalIntegrable 0 r) (cb.abs.intervalIntegrable r t)
    have k := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cb.abs.intervalIntegrable 0 t) (cb.abs.intervalIntegrable t P)
    linarith only [a,b',c,l,j,k]
  rcases le_total x y with h|h
  · exact ordered x y hx.1 h hy.2
  · rw [abs_sub_comm]; exact ordered y x hy.1 h hx.2


private theorem defect_floor {a : ℝ} (ha : Real.pi/2<a) (hπ : a<Real.pi) :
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


def bendWeight (c:ClosedFrenetCurve) (a m s:ℝ) : ℝ :=
  Real.sqrt (Real.cos ((∫z in (0:ℝ)..s,c.curvature z)-m)-Real.cos a)

/-- The actual curvature admits a two-arc signed approximation. The two
labels are angular extrema; the squared defect has an exact action formula. -/
theorem signed_bending_approximation (c:ClosedFrenetCurve)
    (zero:(∫s in 0..c.period,c.curvature s)=0) (cap:2*c.energy*c.period≤36*Real.pi) :
    ∃ m a x y d:ℝ, Real.pi/2<a ∧ a<Real.pi ∧ x∈Icc 0 c.period ∧ y∈Icc 0 c.period ∧
      x≤y ∧ (d=1 ∨ d= -1) ∧
      (∫s in 0..x,c.curvature s)-m= -d*a ∧ (∫s in 0..y,c.curvature s)-m=d*a ∧
      (∀s∈Icc 0 c.period, |(∫z in 0..s,c.curvature z)-m|≤a) ∧
      let D:=c.period*twoArcDefect c.period x y (d*4*zeroTurnAction a/(c.period*(-Real.cos a)))
        c.curvature (bendWeight c a m)
      D=2*c.energy*c.period-16*(zeroTurnAction a)^2/(-Real.cos a) ∧
      D<(2*c.energy*c.period)/100 := by
  let L := c.period
  let θ := fun x => ∫s in 0..x,c.curvature s
  have lp : 0<L := c.period_pos
  have dt (s : ℝ) : HasDerivAt θ (c.curvature s) s := intervalIntegral.integral_hasDerivAt_right
    (c.curvature_continuous.intervalIntegrable 0 s)
    c.curvature_continuous.stronglyMeasurable.stronglyMeasurableAtFilter c.curvature_continuous.continuousAt
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lp.le) ct.continuousOn
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lp.le) ct.continuousOn
  let m := (θ x+θ y)/2
  let a := (θ y-θ x)/2
  let f := fun s => θ s-m
  have cf : Continuous f := ct.sub continuous_const
  have fx : f x= -a := by dsimp only [f,m,a];ring
  have fy : f y=a := by dsimp only [f,m,a];ring
  have inside (s : ℝ) (hs : s∈Icc 0 L) : f s∈Icc (-a) a := by
    have lo : θ x≤θ s := hmin hs
    have hi : θ s≤θ y := hmax hs
    dsimp only [f,m,a]
    constructor <;> linarith
  have an : 0≤a := by dsimp only [a];exact div_nonneg (sub_nonneg.mpr (hmin hy)) (by norm_num)
  have ends : f L=f 0 := by simp [f,θ,L,zero]
  have df (s : ℝ) : HasDerivAt f (c.curvature s) s := (dt s).sub_const m
  have bend : (∫s in 0..L,c.curvature s^2)=2*c.energy := by unfold energy;ring

  have aπ : a<Real.pi := by
    by_contra! large
    have excursion := defect_excursion ends df c.curvature_continuous hx hy
    rw [fx,fy,sub_neg_eq_add,abs_of_nonneg (add_nonneg an an)] at excursion
    have cs := interval_integral_mul_sq_le (f:=fun _ : ℝ => (1:ℝ)) continuous_const
      c.curvature_continuous.abs lp.le
    simp only [one_mul,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
      sq_abs,bend] at cs
    have cost : 4*Real.pi≤∫s in 0..L,|c.curvature s| := by linarith only [large,excursion]
    have cost2 := pow_le_pow_left₀ (show 0≤4*Real.pi by positivity) cost 2
    have bad : 16*Real.pi^2≤2*c.energy*L := by nlinarith only [cost2,cs]
    change 2*c.energy*L≤36*Real.pi at cap
    nlinarith only [bad,cap,mul_pos Real.pi_pos (sub_pos.mpr Real.pi_gt_three)]
  let T := fun s => Complex.exp ((f s:ℂ)*Complex.I)
  have cT : Continuous T := by dsimp only [T];fun_prop
  let A := Complex.exp ((m:ℂ)*Complex.I)*c.tangent 0
  have An : A≠0 := by
    apply mul_ne_zero (Complex.exp_ne_zero _)
    intro h
    have n:=c.tangent_unit 0
    simp [h] at n
  have rel (s : ℝ) : T s*A=c.tangent s := by
    rw [c.tangent_eq_exp_integral_curvature 0 s]
    dsimp only [T,A,f]
    rw [←mul_assoc,←Complex.exp_add]
    push_cast
    congr 2
    ring
  have tz : (∫s in 0..L,T s)=0 := by
    apply mul_right_cancel₀ An
    rw [zero_mul,←intervalIntegral.integral_mul_const]
    simp_rw [rel]
    exact c.tangent_integral_zero
  have re (s : ℝ) : Complex.reCLM (T s)=Real.cos (f s) := by simp [T,Complex.exp_re,Complex.mul_im]
  have coszero : (∫s in 0..L,Real.cos (f s))=0 := by
    simp_rw [←re]
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (cT.intervalIntegrable ..),tz,map_zero]
  have amin : Real.pi/2<a := by
    by_contra! h
    obtain ⟨z,hz,sz⟩ := isPreconnected_Icc.intermediate_value hx hy cf.continuousOn
      (show (0:ℝ)∈Icc (f x) (f y) by rw [fx,fy];exact ⟨neg_nonpos.mpr an,an⟩)
    have co := Real.continuous_cos.comp cf
    have pos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _ : ℝ=>0) (g:=fun s=>Real.cos (f s)) lp continuous_const.continuousOn co.continuousOn
      (fun s hs=>Real.cos_nonneg_of_mem_Icc (by
        obtain ⟨l,r⟩ := inside s ⟨hs.1.le,hs.2⟩
        exact ⟨by linarith,by linarith⟩)) ⟨z,hz,by simp [sz]⟩
    simp only [intervalIntegral.integral_zero,coszero,lt_self_iff_false] at pos

  let w := fun z=>Real.sqrt (Real.cos z-Real.cos a)
  have cw : Continuous w := (Real.continuous_cos.sub continuous_const).sqrt
  let H := fun y => ∫z in (-a)..y,w z
  have dh (s : ℝ) : HasDerivAt H (w s) s :=
    intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable ..)
      (cw.stronglyMeasurableAtFilter _ _) cw.continuousAt

  have even : (∫z in (-a)..0,w z)=zeroTurnAction a := by
    have t := intervalIntegral.integral_comp_neg (a:=0) (b:=a) w
    simpa only [neg_zero,w,Real.cos_neg,zeroTurnAction] using t.symm
  have symm := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cw.intervalIntegrable (-a) 0) (cw.intervalIntegrable 0 a)
  rw [even] at symm
  change zeroTurnAction a+zeroTurnAction a=(∫z in (-a)..a,w z) at symm

  have valid (s : ℝ) (hs : s∈Icc 0 L) : 0≤Real.cos (f s)-Real.cos a := by
    rw [←Real.cos_abs]
    exact sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) aπ.le
      (abs_le.mpr (inside s hs)))
  have sqint : (∫s in (0:ℝ)..L,(w (f s))^2)=L*(-Real.cos a) := by
    unfold w
    rw [intervalIntegral.integral_congr (g:=fun s => Real.cos (f s)-Real.cos a)
      (fun s hs => Real.sq_sqrt (valid s (by rwa [uIcc_of_le lp.le] at hs))),
      intervalIntegral.integral_sub (f:=fun s=>Real.cos (f s)) (g:=fun _=>Real.cos a)
        ((Real.continuous_cos.comp cf).intervalIntegrable ..)
        intervalIntegrable_const,coszero,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring

  have cn:0< -Real.cos a := neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt amin (by linarith [Real.pi_pos]))
  have floor:=defect_floor amin aπ
  have cash : 112<16*(zeroTurnAction a)^2/(-Real.cos a) := (lt_div_iff₀ cn).mpr floor
  have bound : 2*c.energy*L-16*(zeroTurnAction a)^2/(-Real.cos a)<(2*c.energy*L)/100 := by
    change 2*c.energy*L≤36*Real.pi at cap
    linarith only [cash,cap,Real.pi_lt_d4]
  have S : H (f y)-H (f x)=2*zeroTurnAction a := by
    rw [fx,fy]; dsimp only [H]
    rw [intervalIntegral.integral_same,sub_zero,←symm];ring
  have Gper:(H ∘ f) L=(H ∘ f) 0 := by simp only [Function.comp_apply,ends]
  have derivative (s:ℝ) : HasDerivAt (H ∘ f) (c.curvature s*(w ∘ f) s) s := by
    simpa only [Function.comp_apply,mul_comm] using (dh _).comp s (df s)
  have signs (l r d:ℝ) (hl:l∈Icc 0 L) (hr:r∈Icc 0 L) (lr:l≤r) (hd:d=1 ∨ d= -1)
      (fl:f l= -d*a) (fr:f r=d*a) (seam:H (f r)-H (f l)=d*(2*zeroTurnAction a)) :
      ∃ m a x y d:ℝ, Real.pi/2<a ∧ a<Real.pi ∧ x∈Icc 0 c.period ∧ y∈Icc 0 c.period ∧
        x≤y ∧ (d=1 ∨ d= -1) ∧
        (∫s in 0..x,c.curvature s)-m= -d*a ∧ (∫s in 0..y,c.curvature s)-m=d*a ∧
        (∀s∈Icc 0 c.period, |(∫z in 0..s,c.curvature z)-m|≤a) ∧
        let D:=c.period*twoArcDefect c.period x y (d*4*zeroTurnAction a/(c.period*(-Real.cos a)))
          c.curvature (bendWeight c a m)
        D=2*c.energy*c.period-16*(zeroTurnAction a)^2/(-Real.cos a) ∧ D<(2*c.energy*c.period)/100 := by
    refine ⟨m,a,l,r,d,amin,aπ,hl,hr,lr,hd,fl,fr,(fun s hs=>abs_le.mpr (inside s hs)),?_⟩
    let C:=d*4*zeroTurnAction a/(L*(-Real.cos a))
    have e:=twoArcDefect_exact c.curvature_continuous (cw.comp cf) Gper derivative l r C
    simp only [Function.comp_apply,bend,sqint,seam] at e
    have ident : L*twoArcDefect L l r C c.curvature (w ∘ f)=
        2*c.energy*L-16*(zeroTurnAction a)^2/(-Real.cos a) := by
      rw [e]
      dsimp only [C]
      rcases hd with rfl|rfl <;> field_simp [lp.ne',cn.ne'] <;> ring
    exact ⟨ident,ident.trans_lt bound⟩
  rcases le_total x y with h|h
  · exact signs x y 1 hx hy h (Or.inl rfl) (by simpa using fx) (by simpa using fy) (by simpa using S)
  · exact signs y x (-1) hy hx h (Or.inr rfl) (by simpa using fy) (by simpa using fx) (by linarith only [S])

end ClosedSimilarity.LowBending.ClosedFrenetCurve
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.signed_bending_approximation

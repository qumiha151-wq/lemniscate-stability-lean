import LengthGrowth.ActualFlow.MulticoverFlow
import LengthGrowth.ActualFlow.GrowthEquivalence

noncomputable section
open Set MeasureTheory Function
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.RotationalCell

/-- A centered linear primitive gives the sharp periodic evaluation bound. -/
theorem point_mean_sq {u v : ℝ → ℝ} (pu : Periodic u 1) (pv : Periodic v 1)
    (du : ∀ x, HasDerivAt u (v x) x) (cv : Continuous v) (x : ℝ) :
    12*(u x-(∫ t in 0..1,u t))^2 ≤ ∫ t in 0..1,v t^2 := by
  let w := fun t : ℝ => t-x-1/2
  have cw : Continuous w := (continuous_id.sub continuous_const).sub continuous_const
  have dw (t : ℝ) : HasDerivAt w 1 t := ((hasDerivAt_id t).sub_const x).sub_const _
  have cu := continuous_iff_continuousAt.mpr (fun s => (du s).continuousAt)
  have prod (t : ℝ) : HasDerivAt (fun z => w z*u z) (u t+w t*v t) t := by
    apply ((dw t).mul (du t)).congr_deriv
    simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=x+1)
    (fun t _ => prod t) ((cu.add (cw.mul cv)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add (f:=u) (g:=fun s=>w s*v s)
    (cu.intervalIntegrable ..) ((cw.mul cv).intervalIntegrable ..),pu x] at h
  have mean := pu.intervalIntegral_add_eq x 0
  rw [zero_add] at mean
  have moment : (∫ t in x..x+1,w t*v t)=u x-(∫ t in 0..1,u t) := by
    rw [mean] at h
    dsimp only [w] at h
    linarith only [h]
  have prim (t : ℝ) : HasDerivAt (fun z=>w z^3/3) (w t^2) t := by
    apply (((dw t).pow 3).div_const _).congr_deriv
    dsimp;ring
  have ww := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=x+1)
    (fun t _=>prim t) ((cw.pow 2).intervalIntegrable ..)
  have norm : (∫ t in x..x+1,w t^2)=1/12 := by
    rw [ww];dsimp only [w];ring
  have vs : Periodic (fun t=>v t^2) 1 := fun t=>congrArg (·^2) (pv t)
  have vm := vs.intervalIntegral_add_eq x 0
  rw [zero_add] at vm
  have cs := interval_integral_mul_sq_le cw cv (show x≤x+1 by linarith)
  change (∫ t in x..x+1,w t*v t)^2≤(∫ t in x..x+1,w t^2)*(∫t in x..x+1,v t^2) at cs
  rw [moment,norm,vm] at cs
  linarith only [cs]

theorem cell_flux_neg {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (pu : Periodic u 1)
    {p : ℝ} (hp : 0<p) (mass : (∫ t in 0..1,u t^2)=p^2)
    (gap : |∫ t in 0..1,u t|<p*(1-p/Real.sqrt 24)) :
    (∫ t in 0..1,u t*(deriv (deriv u) t+(1/2:ℝ)*u t^3))<0 := by
  let v:=deriv u
  let z:=deriv v
  have dv := (contDiff_infty_iff_deriv.mp hu).2
  have dz := (contDiff_infty_iff_deriv.mp dv).2
  have cu:=hu.continuous
  have cv : Continuous v := dv.continuous
  have cz : Continuous z := dz.continuous
  have pu' := ActualFlow.actual_deriv_periodic pu (hu.differentiable (by simp))
  have uv (t : ℝ) : HasDerivAt (fun s=>u s*v s) (v t^2+u t*z t) t := by
    apply (((hu.differentiable (by simp) t).hasDerivAt).mul
      ((dv.differentiable (by simp) t).hasDerivAt)).congr_deriv
    dsimp only [v,z];ring
  have ib := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _=>uv t) (((cv.pow 2).add (cu.mul cz)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add (f:=fun t=>v t^2) (g:=fun t=>u t*z t)
    ((cv.pow 2).intervalIntegrable ..) ((cu.mul cz).intervalIntegrable ..)] at ib
  have e : u 1=u 0 := by simpa using pu 0
  have e' : v 1=v 0 := by simpa only [zero_add] using pu' 0
  rw [e,e',sub_self] at ib
  by_contra! h
  have flux : (fun t=>u t*(deriv (deriv u) t+1/2*u t^3))=
      (fun t=>u t*z t+(1/2:ℝ)*u t^4) := by funext t;dsimp only [z,v];ring
  rw [flux,intervalIntegral.integral_add (f:=fun t=>u t*z t) (g:=fun t=>(1/2:ℝ)*u t^4)
    ((cu.mul cz).intervalIntegrable ..) (((cu.pow 4).const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at h
  obtain ⟨x,_,mx⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,by norm_num⟩) cu.abs.continuousOn
  let M:=|u x|
  have M0 : 0≤M := abs_nonneg _
  have m2 (s : ℝ) (hs : s∈Icc 0 1) : u s^2≤M^2 := by
    have b:=pow_le_pow_left₀ (abs_nonneg (u s)) (show |u s|≤M from mx hs) 2
    rwa [sq_abs] at b
  have b2:=intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤1 by norm_num)
    ((cu.pow 2).intervalIntegrable ..) (intervalIntegrable_const (c:=M^2)) m2
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at b2
  change (∫t in 0..1,u t^2)≤M^2 at b2
  rw [mass] at b2
  have pM : p≤M := le_of_sq_le_sq b2 M0
  have b4:=intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤1 by norm_num)
    ((cu.pow 4).intervalIntegrable ..) (((cu.pow 2).const_mul (M^2)).intervalIntegrable ..)
    (fun t ht => show u t^4≤M^2*u t^2 by nlinarith only [mul_le_mul_of_nonneg_right (m2 t ht) (sq_nonneg (u t))])
  rw [intervalIntegral.integral_const_mul] at b4
  change (∫t in 0..1,u t^4)≤M^2*(∫t in 0..1,u t^2) at b4
  rw [mass] at b4
  have point:=point_mean_sq pu pu' (fun t=>(hu.differentiable (by simp) t).hasDerivAt) cv x
  let μ:=∫ t in 0..1,u t
  let r:=Real.sqrt 24
  have r0 : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have r2 : r^2=24 := Real.sq_sqrt (by norm_num)
  have square : (u x-μ)^2≤(M*(p/r))^2 := by
    apply le_of_mul_le_mul_left (a:=r^2) _ (sq_pos_of_pos r0)
    rw [show r^2*(M*(p/r))^2=M^2*p^2 by field_simp]
    rw [r2]; change 12*(u x-μ)^2≤(∫t in 0..1,v t^2) at point
    linarith only [point,ib,h,b4]
  have radius : |u x-μ|≤M*(p/r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs]
  have tri : M≤|u x-μ|+|μ| := by
    change |u x|≤_
    simpa only [sub_add_cancel] using abs_add_le (u x-μ) μ
  change |μ|<p*(1-p/r) at gap
  have positive : 0<1-p/r := pos_of_mul_pos_right (lt_of_le_of_lt (abs_nonneg _) gap) hp.le
  linarith only [tri,radius,gap,mul_le_mul_of_nonneg_right pM positive.le]

end LengthGrowth.RotationalCell

namespace LengthGrowth.ActualFlow.PeriodicRegularPosition

private theorem repeat_average {u : ℝ → ℝ} (pu : Periodic u 1) (cu : Continuous u)
    {n : ℕ} (hn : 0<(n:ℝ)) :
    (∫ x in 0..(n:ℝ),u x)/(n:ℝ)=(∫x in 0..1,u x) := by
  have h:=pu.intervalIntegral_add_zsmul_eq (n:ℤ) 0 (fun s t=>cu.intervalIntegrable s t)
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one,zero_add] at h
  rw [h,mul_div_cancel_left₀ _ hn.ne']

/-- The actual material length rate is strictly negative at the barrier. -/
theorem rotational_lengthRate_neg (c : PeriodicRegularPosition) {n : ℕ} (hn : 0<(n:ℝ))
    (symm : Periodic c.closedFrenetCurve.curvature (c.length/n)) {p : ℝ} (hp : 0<p)
    (mass : 2*(materialEnergy c.position c.period*c.length)=(n:ℝ)^2*p^2)
    (gap : |materialSignedCurvature c.position c.period / n|<p*(1-p/Real.sqrt 24)) :
    materialLengthRate c.position c.period<0 := by
  let a:=c.length/n
  have L0:=c.length_pos
  have ha : 0<a := div_pos L0 hn
  have aN : a*(n:ℝ)=c.length := div_mul_cancel₀ _ hn.ne'
  let u:=c.scaledArclengthCurvature a
  let f:=fun t=>deriv (deriv u) t+(1/2:ℝ)*u t^3
  have hu : ContDiff ℝ ∞ u := c.scaledArclengthCurvature_smooth a
  have pu : Periodic u 1 := by
    intro t
    change a*c.closedFrenetCurve.curvature (a*(t+1))=a*c.closedFrenetCurve.curvature (a*t)
    rw [mul_add,mul_one,symm (a*t)]
  have dv:=(contDiff_infty_iff_deriv.mp hu).2
  have dz:=(contDiff_infty_iff_deriv.mp dv).2
  have pz:=actual_deriv_periodic (actual_deriv_periodic pu (hu.differentiable (by simp)))
    (dv.differentiable (by simp))
  have cf : Continuous f := dz.continuous.add ((hu.continuous.pow 3).const_mul _)
  have pf : Periodic f 1 := fun t=>by dsimp only [f];rw [pu t,pz t]
  have moment:=c.scaledArclengthCurvature_moment ha hn aN
  have one:=moment 1 0
  have two:=moment 2 0
  have work:=moment 1 1
  simp only [pow_zero,pow_one,mul_one] at one two work
  change (∫t in 0..(n:ℝ),u t)/n=a/c.length*(materialSignedCurvature c.position c.period) at one
  change (∫t in 0..(n:ℝ),u t^2)/n=a^2/c.length*(∫s in 0..c.period,
    curvature c.position s^2*speed c.position s) at two
  change (∫t in 0..(n:ℝ),u t*f t)/n=a*a^3/c.length*(materialLengthRate c.position c.period) at work
  rw [repeat_average pu hu.continuous hn] at one
  rw [repeat_average (u:=fun t=>u t^2) (fun t=>congrArg (·^2) (pu t)) (hu.continuous.pow 2) hn] at two
  rw [repeat_average (u:=fun t=>u t*f t) (fun t=>congrArg₂ (·*·) (pu t) (pf t)) (hu.continuous.mul cf) hn] at work
  have avg : (∫t in 0..1,u t)=materialSignedCurvature c.position c.period/n := by
    rw [one];dsimp only [a];field_simp [L0.ne',hn.ne']
  have eint : (∫s in 0..c.period,curvature c.position s^2*speed c.position s)=
      2*materialEnergy c.position c.period := by unfold materialEnergy;ring
  have mass' : (∫t in 0..1,u t^2)=p^2 := by
    rw [two,eint];dsimp only [a]
    field_simp [L0.ne',hn.ne']
    linear_combination mass
  have neg:=RotationalCell.cell_flux_neg hu pu hp mass' (avg ▸ gap)
  change (∫t in 0..1,u t*f t)<0 at neg
  rw [work] at neg
  exact neg_of_mul_neg_right neg (by positivity)

end LengthGrowth.ActualFlow.PeriodicRegularPosition

namespace LengthGrowth.ActualFlow.ForwardImmersion

/-- A geometric period of the actual arclength curvature on every nonnegative
time slice. Its propagation from the initial symmetry uses PDE uniqueness. -/
def HasRotationalCells (c : ForwardImmersion) (n : ℕ) : Prop :=
  ∀t (ht : 0≤t), Periodic (c.regularPositionAt ht).closedFrenetCurve.curvature (c.length t/n)

theorem rotational_bending_invariant (c : ForwardImmersion) (hf : c.IsNormalFEF)
    {n : ℕ} (hn : 0<(n:ℝ)) (symm : c.HasRotationalCells n) {p : ℝ} (hp : 0<p)
    (gap : |materialSignedCurvature (c.position 0) c.period / n|<p*(1-p/Real.sqrt 24))
    (initial : 2*c.normalizedProduct 0≤(n:ℝ)^2*p^2) {t : ℝ} (ht : 0≤t) :
    2*c.normalizedProduct t≤(n:ℝ)^2*p^2 := by
  apply LengthGrowth.DefectFour.sublevel_forward (U:=fun s=>2*c.normalizedProduct s)
    ht (continuousOn_const.mul c.normalizedProduct_continuousOn) initial
  intro s hs eq
  have gs:=gap
  rw [←c.signedCurvature_eq_initial hs] at gs
  have neg : c.lengthRate s<0 :=
    (c.regularPositionAt hs).rotational_lengthRate_neg hn (symm s hs) hp eq gs
  have ep := (c.regularPositionAt hs).material_energy_pos
  have ep' : 0<c.energy s := ep
  have loss := mul_nonneg (c.length_pos hs).le (c.dissipation_nonneg s)
  exact ⟨2*(c.energy s*c.lengthRate s-c.length s*c.dissipation s),
    by linarith only [mul_neg_of_pos_of_neg ep' neg,loss],
    (c.normalizedProduct_right_derivative hf hs).const_mul 2⟩

theorem quarter_length_of_rotational_cells (c : ForwardImmersion) (hf : c.IsNormalFEF)
    {n : ℕ} (hn : 0<(n:ℝ)) (symm : c.HasRotationalCells n) {p : ℝ} (hp : 0<p)
    (gap : |materialSignedCurvature (c.position 0) c.period / n|<p*(1-p/Real.sqrt 24))
    (initial : 2*c.normalizedProduct 0≤(n:ℝ)^2*p^2) : c.HasQuarterLengthBound := by
  apply (c.quarter_length_iff_bounded_energyLength hf).2
  refine ⟨(n:ℝ)^2*p^2/2,fun t ht=>?_⟩
  change c.normalizedProduct t≤_
  linarith only [c.rotational_bending_invariant hf hn symm hp gap initial ht]

end LengthGrowth.ActualFlow.ForwardImmersion

#print axioms LengthGrowth.RotationalCell.cell_flux_neg
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_of_rotational_cells

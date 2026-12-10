import Migration.FourierAllChargedProfiles

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input

private theorem coarse_form {K W J z d e : ℝ} (hk : |K|≤7) (hj : |J|≤8) :
    squareForm 0 K W J z d e≤ -e^2+123*d^2+196*z^2 := by
  have kj : |K*J|≤56 := by
    rw [abs_mul]
    calc
      _ ≤ (7:ℝ)*8 := mul_le_mul hk hj (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have p : potential 0 K W J≤196 := by
    unfold potential
    nlinarith only [neg_abs_le (K*J),kj,sq_nonneg W,show 0≤K^4 by positivity]
  have k : K^2≤49 := by
    have := pow_le_pow_left₀ (abs_nonneg K) hk 2
    norm_num [sq_abs] at this
    exact this
  unfold squareForm
  nlinarith only [mul_le_mul_of_nonneg_right k (sq_nonneg d),
    mul_le_mul_of_nonneg_right p (sq_nonneg z),sq_nonneg d]

private theorem signed_point {K W J z d e : ℝ} (hk : |K|≤7) (hj : |J|≤8) :
    squareForm 0 K W J z d e ≤
      (9999/10000)*(squareForm 0 K W J z d e-(z^2+d^2)/80)+2*z^2+(1/40)*(d^2+z*e) := by
  nlinarith only [coarse_form (W:=W) (z:=z) (d:=d) (e:=e) hk hj,
    sq_nonneg (e+125*z),sq_nonneg z,sq_nonneg d]

/-- The unfavorable signed first-derivative term is absorbed by the negative
second-derivative square and the periodic boundary flux. -/
theorem fallback_of_signed (L : ℝ) (hL : 0≤L) (K W J z d e : ℝ→ℝ)
    (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (hk : ∀y∈Set.Icc 0 L, |K y|≤7) (hj : ∀y∈Set.Icc 0 L, |J y|≤8)
    (dz : ∀y,HasDerivAt z (d y) y) (dd : ∀y,HasDerivAt d (e y) y) (ce : Continuous e)
    (pz : z L=z 0) (pd : d L=d 0)
    (signed : (∫y in (0:ℝ)..L,squareForm 0 (K y) (W y) (J y) (z y) (d y) (e y)-
      ((z y)^2+(d y)^2)/80)≤∫y in (0:ℝ)..L,(z y)^2) :
    (∫y in (0:ℝ)..L,squareForm 0 (K y) (W y) (J y) (z y) (d y) (e y))≤
      3*∫y in (0:ℝ)..L,(z y)^2 := by
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun x=>(dz x).continuousAt
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun x=>(dd x).continuousAt
  let Q:=fun y=>squareForm 0 (K y) (W y) (J y) (z y) (d y) (e y)
  let A:=fun y=>Q y-((z y)^2+(d y)^2)/80
  let B:=fun y=>(z y)^2
  let G:=fun y=>(d y)^2+z y*e y
  have cq : Continuous Q := by unfold Q squareForm potential;fun_prop
  have ca : Continuous A := by unfold A;fun_prop
  have cb : Continuous B := cz.pow 2
  have cg : Continuous G := by unfold G;fun_prop
  have dflux (y : ℝ) : HasDerivAt (fun x=>z x*d x) (G y) y := by
    apply ((dz y).mul (dd y)).congr_deriv
    dsimp only [G];ring
  have flux := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=L)
    (fun y _=>dflux y) (cg.intervalIntegrable ..)
  have gz : (∫y in (0:ℝ)..L,G y)=0 := by simpa only [pz,pd,sub_self] using flux
  have c₁ : Continuous (fun y=>(9999/10000:ℝ)*A y) := continuous_const.mul ca
  have c₂ : Continuous (fun y=>(2:ℝ)*B y) := continuous_const.mul cb
  have c₃ : Continuous (fun y=>(1/40:ℝ)*G y) := continuous_const.mul cg
  have h := intervalIntegral.integral_mono_on (μ:=volume) hL (cq.intervalIntegrable ..)
    (((c₁.add c₂).add c₃).intervalIntegrable ..)
    (fun y hy=>signed_point (W:=W y) (z:=z y) (d:=d y) (e:=e y) (hk y hy) (hj y hy))
  change (∫y in (0:ℝ)..L,Q y)≤∫y in (0:ℝ)..L,(9999/10000)*A y+2*B y+(1/40)*G y at h
  have plus (f g : ℝ→ℝ) (cf : Continuous f) (cg' : Continuous g) :
      (∫y in (0:ℝ)..L,f y+g y)=(∫y in (0:ℝ)..L,f y)+∫y in (0:ℝ)..L,g y :=
    intervalIntegral.integral_add (cf.intervalIntegrable ..) (cg'.intervalIntegrable ..)
  rw [plus (fun y=>(9999/10000:ℝ)*A y+2*B y) (fun y=>(1/40:ℝ)*G y) (c₁.add c₂) c₃,
    plus (fun y=>(9999/10000:ℝ)*A y) (fun y=>2*B y) c₁ c₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,gz,mul_zero,add_zero] at h
  have hb : 0≤∫y in (0:ℝ)..L,B y :=
    intervalIntegral.integral_nonneg_of_forall hL (fun y=>sq_nonneg (z y))
  change (∫y in (0:ℝ)..L,A y)≤∫y in (0:ℝ)..L,B y at signed
  change (∫y in (0:ℝ)..L,Q y)≤3*∫y in (0:ℝ)..L,B y
  linarith only [signed,h,hb]

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.fallback_of_signed

import LengthGrowth.ActualFlow.NashPeriodicMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

section
open MeasureTheory
namespace LengthGrowth.ClosedFrenetCurve

/-- On the true geometric rate cone, testing the force ball against
four times the signed mean minus curvature estimates the signed cubic
and the force-length derivative jointly. No virial bound is necessary. -/
theorem physical_joint_force_test (c : ClosedFrenetCurve) (μ : ℝ)
    (mean : (∫x in 0..c.period,c.curvature x)=c.period*μ)
    (rate : c.period*c.dissipation≤c.energy*(∫x in 0..c.period,c.curvature x*c.force x)) :
    let B:=2*c.energy
    let weight:=c.energy/(2*c.period)
    let J:=∫x in 0..c.period,c.curvature x*c.force x
    let C:=∫x in 0..c.period,c.curvature x^3
    (2*μ*C-J-weight*(4*c.period*μ^2-B))^2 ≤ (8*c.period*μ^2+B)*(weight^2*B) := by
  dsimp only
  let weight:=c.energy/(2*c.period)
  let g:=fun s=>4*μ-c.curvature s
  have hp:=c.period_pos
  have ck:=c.curvature_continuous
  have cf:=c.force_continuous
  have cg : Continuous g:=continuous_const.sub ck
  have eb : 2*weight*c.period=c.energy := by dsimp [weight];field_simp
  have eb' : (∫s in 0..c.period,c.curvature s^2)=2*c.energy := by unfold energy;ring
  have jrate : c.dissipation≤2*weight*(∫s in 0..c.period,c.curvature s*c.force s) := by
    apply le_of_mul_le_mul_left (a:=c.period) _ hp
    calc
      _ ≤ _ := rate
      _ = _ := by rw [←eb];ring
  have ball:=c.growthResidual_square
  change (∫s in 0..c.period,c.growthResidual s^2)=
    c.dissipation-2*weight*(∫s in 0..c.period,c.curvature s*c.force s)+weight^2*(2*c.energy) at ball
  have small : (∫s in 0..c.period,c.growthResidual s^2)≤weight^2*(2*c.energy) := by linarith only [jrate,ball]
  have gs : (∫s in 0..c.period,g s^2)=8*c.period*μ^2+2*c.energy := by
    calc
      _ = ∫s in 0..c.period,(4*μ)^2-(8*μ)*c.curvature s+c.curvature s^2 := by
        apply intervalIntegral.integral_congr;intro s _;dsimp [g];ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
          [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const,sub_zero,smul_eq_mul,mean,eb']
        ring
  have gp : (∫s in 0..c.period,g s*c.growthResidual s)=
      2*μ*(∫s in 0..c.period,c.curvature s^3)-(∫s in 0..c.period,c.curvature s*c.force s)-
      weight*(4*c.period*μ^2-2*c.energy) := by
    calc
      _ = ∫s in 0..c.period,(4*μ)*c.force s-c.curvature s*c.force s-
          (4*μ*weight)*c.curvature s+weight*c.curvature s^2 := by
        apply intervalIntegral.integral_congr;intro s _;dsimp [g,weight,growthResidual];ring
      _ = _ := by
        simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
          [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
           mean,eb',c.bending_force_mean]
        ring
  have cs:=interval_integral_mul_sq_le cg c.growthResidual_continuous hp.le
  rw [gp,gs] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left small (by have := c.energy_pos; positivity))

end LengthGrowth.ClosedFrenetCurve
end

section
open MeasureTheory Set
namespace LengthGrowth.ClosedFrenetCurve

/-- The joint test and the sharp fourth moment give a strict sign directly
on once-turning curves up to the explicit comparison-curve threshold. -/
theorem nash_bending_one_turn_strict (c : ClosedFrenetCurve)
    (turning : (∫s in 0..c.period,c.curvature s)=2*Real.pi)
    (above : 4*Real.pi^2<2*c.energy*c.period)
    (below : 2*c.energy*c.period≤(57069/5000)*Real.pi^2) :
    c.energy*(∫s in 0..c.period,c.curvature s*c.force s)<c.period*c.dissipation := by
  by_contra! bad
  let L := c.period
  let B := 2*c.energy
  let μ := 2*Real.pi/L
  let u := fun s => c.curvature s-μ
  let V := ∫s in 0..L,u s^2
  let I₃ := ∫s in 0..L,u s^3
  let I₄ := ∫s in 0..L,u s^4
  let J := ∫s in 0..L,c.curvature s*c.force s
  let C := ∫s in 0..L,c.curvature s^3
  let Q := c.curvatureGradientSquare
  let P := L*μ^2
  have lp : 0<L := c.period_pos
  have mp : 0<μ := by dsimp [μ];positivity
  have pp : 0≤P := by dsimp [P];positivity
  have turn : L*μ=2*Real.pi := by dsimp [μ];field_simp
  have turn2 : (L*μ)^2=4*Real.pi^2 := by rw [turn];ring
  change 4*Real.pi^2<B*L at above
  change B*L≤(57069/5000)*Real.pi^2 at below
  have mean := turning.trans turn.symm
  obtain ⟨avg,m2,m3,m4⟩ := BendingSublevel.centered_moments c.curvature_continuous mean
  change (∫s in 0..L,u s)=0 at avg
  change (∫s in 0..L,c.curvature s^2)=L*μ^2+V at m2
  change C=L*μ^3+3*μ*V+I₃ at m3
  change (∫s in 0..L,c.curvature s^4)=L*μ^4+6*μ^2*V+4*μ*I₃+I₄ at m4
  have bend : B=P+V := by
    change 2*((∫s in 0..L,c.curvature s^2)/2)=L*μ^2+V
    linarith only [m2]
  have piden : L*P=4*Real.pi^2 := by dsimp only [P];linarith only [turn2]
  rw [bend] at above below
  have vp : 0<V := pos_of_mul_pos_right (show 0<L*V by linarith only [above,piden]) lp.le
  have cap : V≤2*P := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    linarith only [below,piden,sq_nonneg Real.pi]
  have joint:=c.physical_joint_force_test μ mean bad
  let X:=4*L*(2*μ*C-J)-B*(4*P-B)
  have fid : c.energy/(2*c.period)=B/(4*L) := by dsimp [B,L];ring
  dsimp only at joint
  rw [fid] at joint
  rw [mul_assoc 4 c.period (μ^2),mul_assoc 8 c.period (μ^2)] at joint
  change (2*μ*C-J-(B/(4*L))*(4*P-B))^2≤(8*P+B)*((B/(4*L))^2*B) at joint
  have xl : 4*L*(2*μ*C-J-(B/(4*L))*(4*P-B))=X := by dsimp [X];field_simp
  have sq : X^2≤(P+V)^3*(9*P+V) := by
    rw [←xl,mul_pow]
    calc
      _ ≤ (4*L)^2*((8*P+B)*((B/(4*L))^2*B)) := mul_le_mul_of_nonneg_left joint (sq_nonneg _)
      _ = _ := by rw [bend];field_simp;ring
  have xu := LengthGrowth.NashConstants.scaled_sixty_one pp vp.le cap sq
  have jid:=c.curvature_gradient_identity
  change Q=(∫s in 0..L,c.curvature s^4)/2-J at jid
  rw [m4] at jid
  have xeq : X=4*L*(Q-I₄/2+3*μ^2*V+(3/2)*L*μ^4)-(P+V)*(3*P-V) := by
    dsimp only [X]
    rw [bend,m3,jid]
    ring
  rw [xeq] at xu
  have quart : Q+61/50*μ^2*V≤I₄/2 := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    dsimp only [P] at xu
    linarith only [xu]
  have qpos : 0<Q := BendingSublevel.positive_gradient_of_variance c μ avg vp
  let A := ∫s in 0..L,(max (u s) 0)^2
  let N := ∫s in 0..L,(max (-u s) 0)^2
  let M := ∫s in 0..L,max (u s) 0
  have du (s : ℝ) : HasDerivAt u (c.curvature₁ s) s := (c.curvature_deriv s).sub_const μ
  have pu : Function.Periodic u L := fun s => congrArg (fun x=>x-μ) (c.curvature_periodic s)
  have gn:=BendingSublevel.periodic_split_fourth lp du c.curvature₁_continuous pu c.curvature₁_periodic avg
  change 3*I₄^2≤(A^3+N^3)*Q at gn
  obtain ⟨total,mass,nh⟩:=BendingSublevel.periodic_nash_pair lp du c.curvature₁_continuous pu c.curvature₁_periodic avg vp
  change V=A+N at total
  change M^2*(A+N)≤L*(A*N) at mass
  rw [←total] at mass
  change (16*Real.pi^2/27)*(A^3+N^3)≤M^4*Q at nh
  have ap : 0≤A := intervalIntegral.integral_nonneg_of_forall lp.le (fun s=>sq_nonneg (max (u s) 0))
  have np : 0≤N := intervalIntegral.integral_nonneg_of_forall lp.le (fun s=>sq_nonneg (max (-u s) 0))
  have gnash:=LengthGrowth.NashConstants.combine_sign_moments lp vp qpos.le ap np total mass gn nh
  have i4 : 0≤I₄ := intervalIntegral.integral_nonneg_of_forall lp.le (fun s=>by positivity)
  have qband : 2*(L^2*Q/V+(61/50)*(4*Real.pi^2))≤(L*V)*(L*I₄/V^2) := by
    apply le_of_mul_le_mul_right (a:=V) _ vp
    calc
      _ = 2*L^2*(Q+(61/50)*μ^2*V) := by rw [←turn2];field_simp
      _ ≤ L^2*I₄ := by linarith only [mul_le_mul_of_nonneg_left quart (sq_nonneg L)]
      _ = _ := by field_simp
  have dcap : L*V≤(37069/5000)*Real.pi^2 := by linarith only [piden,below]
  exact LengthGrowth.NashConstants.no_first_band_needed (by positivity) dcap qband gnash

end LengthGrowth.ClosedFrenetCurve
end

section
open MeasureTheory Set
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem nash_bending_negative_turn_strict
    (turning : (∫ s in 0..c.period,c.curvature s)= -(2*Real.pi))
    (above : 4*Real.pi^2<2*c.energy*c.period)
    (below : 2*c.energy*c.period≤(57069/5000)*Real.pi^2) :
    c.energy*(∫ s in 0..c.period,c.curvature s*c.force s)<c.period*c.dissipation := by
  have t : (∫ s in 0..c.bendingReflection.period,c.bendingReflection.curvature s)=2*Real.pi := by
    change (∫ s in 0..c.period,-c.curvature s)=_
    rw [intervalIntegral.integral_neg,turning,neg_neg]
  have h := c.bendingReflection.nash_bending_one_turn_strict t
    (by rwa [c.bending_reflection_energy]) (by rwa [c.bending_reflection_energy])
  rw [c.bending_reflection_energy,c.bending_reflection_dissipation] at h
  simp only [c.bending_reflection_force] at h
  change c.energy*(∫ s in 0..c.period,(-c.curvature s)*(-c.force s))<c.period*c.dissipation at h
  simpa only [neg_mul_neg] using h

end LengthGrowth.ClosedFrenetCurve
end

section
open MeasureTheory Set
namespace LengthGrowth.ClosedFrenetCurve

/-- The global supporting line to cosine as a function of its squared angle. -/
theorem square_add_pi_cos (x : ℝ) : Real.pi^2/4 ≤ x^2+Real.pi*Real.cos x := by
  suffices aux : ∀ y : ℝ, 0≤y → Real.pi^2/4 ≤ y^2+Real.pi*Real.cos y by
    simpa only [sq_abs,Real.cos_abs] using aux |x| (abs_nonneg x)
  intro y hy
  by_cases h : Real.pi/2≤y
  · let t := y-Real.pi/2
    have ht : 0≤t := sub_nonneg.mpr h
    have eq : Real.sin t= -Real.cos y := by simp [t,Real.sin_sub]
    have s := Real.sin_le ht
    rw [eq] at s
    dsimp only [t] at s
    nlinarith only [mul_le_mul_of_nonneg_left s Real.pi_pos.le,sq_nonneg (y-Real.pi/2)]
  · let t := Real.pi/2-y
    have ht : 0≤t := by dsimp [t];linarith
    have eq : Real.sin t=Real.cos y := by simp [t,Real.sin_sub]
    have s := Real.sin_ge_sub_cube ht
    rw [eq] at s
    have ht' : t≤Real.pi/2 := by dsimp [t];linarith
    have pi2 : Real.pi^2<12 := by
      have h1 := Real.pi_lt_d2
      nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<3.15+Real.pi by positivity)]
    have bound : 0≤6-Real.pi*t := by nlinarith only [pi2,mul_le_mul_of_nonneg_left ht' Real.pi_pos.le]
    have err := mul_nonneg (sq_nonneg t) bound
    have core : Real.pi^2/4≤(Real.pi/2-t)^2+Real.pi*Real.cos y := by
      nlinarith only [err,mul_le_mul_of_nonneg_left s Real.pi_pos.le]
    convert core using 1
    dsimp [t]
    ring

/-- Any zero-turn closed Frenet curve has normalized bending at least π⁴. -/
theorem zero_turn_pi_fourth (c : ClosedFrenetCurve)
    (zero : (∫s in 0..c.period,c.curvature s)=0) : Real.pi^4≤2*c.energy*c.period := by
  let L := c.period
  let θ := fun x => ∫s in 0..x,c.curvature s
  let m := (∫s in 0..L,θ s)/L
  let f := fun s => θ s-m
  have lp : 0<L := c.period_pos
  have dt (s : ℝ) : HasDerivAt θ (c.curvature s) s := intervalIntegral.integral_hasDerivAt_right
    (c.curvature_continuous.intervalIntegrable 0 s)
    c.curvature_continuous.stronglyMeasurable.stronglyMeasurableAtFilter c.curvature_continuous.continuousAt
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  have cf : Continuous f := ct.sub continuous_const
  have avg : (∫s in 0..L,f s)=0 := by
    dsimp only [f]
    rw [intervalIntegral.integral_sub (ct.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    dsimp only [m]
    field_simp
    ring
  have per : f L=f 0 := by simp [f,θ,L,zero]
  have w := periodic_wirtinger lp (fun s=>(f s:ℂ)) (fun s=>(c.curvature s:ℂ))
    (by rw [per]) (fun s=>((dt s).sub_const m).ofReal_comp)
    (Complex.continuous_ofReal.comp c.curvature_continuous) (by rw [intervalIntegral.integral_ofReal,avg];simp)
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at w
  let T := fun s => Complex.exp ((f s:ℂ)*Complex.I)
  have cT : Continuous T := by dsimp only [T];fun_prop
  let A := Complex.exp ((m:ℂ)*Complex.I)*c.tangent 0
  have an : A≠0 := by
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
    apply mul_right_cancel₀ an
    rw [zero_mul,←intervalIntegral.integral_mul_const]
    simp_rw [rel]
    exact c.tangent_integral_zero
  have re (s : ℝ) : Complex.reCLM (T s)=Real.cos (f s) := by simp [T,Complex.exp_re,Complex.mul_im]
  have coszero : (∫s in 0..L,Real.cos (f s))=0 := by
    simp_rw [←re]
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (cT.intervalIntegrable ..),tz,map_zero]
  have hfloor : (∫_ in 0..L,Real.pi^2/4)≤(∫s in 0..L,f s^2+Real.pi*Real.cos (f s)) :=
    intervalIntegral.integral_mono_on lp.le
      (continuous_const.intervalIntegrable ..)
      (((cf.pow 2).add ((Real.continuous_cos.comp cf).const_mul Real.pi)).intervalIntegrable ..)
      (fun s _=>square_add_pi_cos (f s))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add (f:=fun s=>f s^2) (g:=fun s=>Real.pi*Real.cos (f s))
      ((cf.pow 2).intervalIntegrable ..) (((Real.continuous_cos.comp cf).const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,coszero,mul_zero,add_zero] at hfloor
  have b : (∫s in 0..L,c.curvature s^2)=2*c.energy := by unfold energy;ring
  rw [b] at w
  apply le_of_mul_le_mul_left (a:=L) _ lp
  change L*Real.pi^4≤L*(2*c.energy*L)
  linarith only [mul_le_mul_of_nonneg_left hfloor (sq_nonneg (2*Real.pi)),w]

end LengthGrowth.ClosedFrenetCurve
end

section
open MeasureTheory Set
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem nash_below_pi_fourth_turning
    (below : 2*c.energy*c.period<Real.pi^4) :
    (∫ s in 0..c.period,c.curvature s)=2*Real.pi ∨
      (∫ s in 0..c.period,c.curvature s)= -(2*Real.pi) := by
  obtain ⟨n,h⟩ := c.curvature_turns_integer
  have cs := LengthGrowth.interval_integral_mul_sq_le (f:=fun _ : ℝ => (1:ℝ))
    continuous_const c.curvature_continuous c.period_pos.le
  have cc : (∫ s in 0..c.period,c.curvature s)^2≤2*c.energy*c.period := by
    unfold energy
    have bound : (∫ s in 0..c.period,c.curvature s)^2≤c.period*(∫ s in 0..c.period,c.curvature s^2) := by
      simpa using cs
    linarith only [bound]
  have pgt : Real.pi^2<16 := by
    nlinarith only [mul_pos (sub_pos.mpr Real.pi_lt_four) (show 0<4+Real.pi by positivity)]
  have p4 : Real.pi^4<16*Real.pi^2 := by
    nlinarith only [mul_lt_mul_of_pos_right pgt (sq_pos_of_pos Real.pi_pos)]
  have nz : n≠0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_mul] at h
    linarith only [c.zero_turn_pi_fourth h,below]
  rw [h] at cc
  have small : (n:ℝ)^2<4 := by
    by_contra! large
    nlinarith only [cc,below,mul_le_mul_of_nonneg_right large (sq_nonneg (2*Real.pi)),p4]
  have nsq : n^2<4 := by exact_mod_cast small
  have vals : n=1 ∨ n= -1 := by
    have hi : n<2 := by nlinarith only [nsq,sq_nonneg (n-2)]
    have lo : -2<n := by nlinarith only [nsq,sq_nonneg (n+2)]
    omega
  rcases vals with rfl|rfl
  · left; simpa using h
  · right; simpa using h

end LengthGrowth.ClosedFrenetCurve
end

#print axioms LengthGrowth.ClosedFrenetCurve.nash_below_pi_fourth_turning

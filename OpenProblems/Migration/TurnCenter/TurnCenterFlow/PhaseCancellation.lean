import TurnCenterFlow.OneTurnFourier

/-! # Closure controls the two projections of the angle error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace MigrationGeometry.Flow.TurnCenter
namespace Actual

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem chord_bound (x : ℝ) : ‖Complex.exp ((x:ℂ)*I)-1‖≤|x| := by
  rw [mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
  have b : |Real.sin (x/2)|≤|x/2| := Real.abs_sin_le_abs
  rw [abs_div] at b
  norm_num at b ⊢
  linarith only [b]

theorem phase_error (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*I)-1-x*I‖ ≤ x^2/2 := by
  let z : ℂ := x*I
  let F (s : ℝ) := Complex.exp (z*s)-z*s
  let G (s : ℝ) := z*(Complex.exp (z*s)-1)
  have d (s : ℝ) : HasDerivAt F (G s) s := by
    have i : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 s := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x:=s))
    have h := i.const_mul z
    apply (h.cexp.sub h).congr_deriv
    unfold G
    ring
  have c : Continuous G := by unfold G;fun_prop
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => d s) (c.intervalIntegrable 0 1 (μ:=volume))
  simp only [F,Complex.ofReal_one,Complex.ofReal_zero,mul_zero,mul_one,sub_zero,Complex.exp_zero] at i
  rw [show Complex.exp (x*I)-1-x*I=Complex.exp z-z-1 by unfold z;ring,←i]
  have v (s : ℝ) (h : s ∈ Ioc (0:ℝ) 1) : ‖G s‖≤x^2*s := by
    rw [show G s=(x*I)*(Complex.exp (((x*s:ℝ):ℂ)*I)-1) by
      unfold G z;push_cast;rw [mul_right_comm (x:ℂ) I (s:ℂ)]]
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (chord_bound _) (abs_nonneg x)).trans
    rw [abs_mul,abs_of_pos h.1,←mul_assoc,←sq,sq_abs]
  have h : Continuous (fun s : ℝ => x^2*s) := by fun_prop
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall v) (h.intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_const_mul,integral_id]
  norm_num
  linarith

end Slice

end

/-! ## The same closure cancellation in either direction -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


/-- Closure cancels the constant term in either expansion. -/
theorem twice {Z : ℝ → ℂ} (cz : Continuous Z) (nz : ∀ s, ‖Z s‖=1)
    (i : (∫ s in 0..p.L, Z s) = 0) {a : ℝ} (a1 : |a|=1)
    (j : (∫ s in 0..p.L, Z s*Complex.exp (((a*p.angle s:ℝ):ℂ)*I))=0) :
    ‖∫ s in 0..p.L, Z s*(p.angle s:ℂ)‖ ≤ p.L*p.m^2/2 := by
  let R (s) := Z s*Complex.exp (((a*p.angle s:ℝ):ℂ)*I)-Z s-
    ((a:ℂ)*I)*(Z s*(p.angle s:ℂ))
  have b (s) : ‖R s‖ ≤ (1/2)*p.angle s^2 := by
    have h : R s = Z s*(Complex.exp (((a*p.angle s:ℝ):ℂ)*I)-1-↑(a*p.angle s)*I) := by
      unfold R;push_cast;ring
    rw [h,norm_mul,nz,one_mul]
    apply (phase_error _).trans
    rw [mul_pow,←sq_abs a,a1]
    linarith only
  have cw : Continuous (fun s => (1/2:ℝ)*p.angle s^2) := by fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (f:=R) p.lp.le
    (Filter.Eventually.of_forall (fun s _ => b s)) (cw.intervalIntegrable _ _ (μ:=volume))
  unfold R at h
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (cz.intervalIntegrable _ _),j,i,sub_zero,zero_sub,
    intervalIntegral.integral_const_mul,norm_neg,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,a1,one_mul,one_mul,intervalIntegral.integral_const_mul,
    p.mass (fun s => p.angle s^2),p.m2] at h
  linarith only [h]

theorem base_avg : (∫ s in 0..p.L, p.base s)=0 := by
  have c : Continuous (fun s => (p.rate:ℂ)*I*p.base s) := by fun_prop
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => p.dBase s) (c.intervalIntegrable 0 p.L (μ:=volume))
  rw [show p.base p.L=p.base 0 by simpa using p.base_per 0,sub_self,
    intervalIntegral.integral_const_mul] at j
  exact (mul_eq_zero.mp j).resolve_left (mul_ne_zero (by exact_mod_cast p.wn) Complex.I_ne_zero)

theorem tangent_zero : (∫ s in 0..p.L, p.c.tangent s)=0 := by
  have c := continuous_iff_continuousAt.mpr (fun s => (p.c.tangent_deriv s).continuousAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => p.c.curve_deriv s) (c.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (by simpa using p.c.curve_periodic 0)

theorem angle_base : ‖∫ s in 0..p.L, p.base s*(p.angle s:ℂ)‖ ≤ p.L*p.m^2/2 := by
  apply p.twice p.base_cont p.base_norm p.base_avg (a:=1) (by norm_num)
  simp_rw [one_mul,←p.frame_eq]
  exact p.tangent_zero

theorem angle_tangent : ‖∫ s in 0..p.L, p.c.tangent s*(p.angle s:ℂ)‖ ≤ p.L*p.m^2/2 := by
  have c := continuous_iff_continuousAt.mpr (fun s => (p.c.tangent_deriv s).continuousAt)
  apply p.twice c p.c.tangent_unit p.tangent_zero (a:= -1) (by norm_num)
  simp_rw [neg_one_mul,Complex.ofReal_neg]
  exact p.base_avg

end Slice

end

/-! ## Closure controls either first Fourier coefficient -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem first_angle (e : |p.n|=1) (j : ℤ) (h : |j|=1) :
    p.power p.angle j ≤ (p.m^2/2)^2 := by
  have b : |(j:ℝ)|=1 := by exact_mod_cast h
  let Y (s : ℝ) := Complex.exp (2*π*I*(-(j:ℂ))*s/p.L)*(p.angle s:ℂ)
  have a : ‖∫ s in 0..p.L, Y s‖ ≤ p.L*p.m^2/2 := by
    have i : -(j:ℝ)=p.n ∨ -(j:ℝ) = -p.n := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [neg_sq,←sq_abs (j:ℝ),←sq_abs p.n,b,e]
    have k : p.rate=2*π*p.n/p.L := rfl
    have y (s) : p.base s = p.base 0*Complex.exp (2*π*I*(p.n:ℂ)*s/p.L) := by
      rw [p.solve s,k]
      push_cast
      congr 2
      ring
    have z : ‖∫ s in 0..p.L, Complex.exp (2*π*I*(p.n:ℂ)*s/p.L)*(p.angle s:ℂ)‖ ≤ p.L*p.m^2/2 := by
      rw [←one_mul (‖∫ s in 0..p.L, _‖),←p.base_norm 0,←norm_mul,
        ←intervalIntegral.integral_const_mul]
      refine le_trans (le_of_eq (congrArg norm (intervalIntegral.integral_congr ?_))) p.angle_base
      intro s _
      dsimp only
      rw [y s,mul_assoc (p.base 0)]
    rcases i with i|i
    · have r : -(j:ℂ) = (p.n:ℂ) := by exact_mod_cast i
      simpa only [Y,r] using z
    · have r : -(j:ℂ) = -(p.n:ℂ) := by exact_mod_cast i
      have a (s : ℝ) : Y s=conj (Complex.exp (2*π*I*(p.n:ℂ)*s/p.L)*(p.angle s:ℂ)) := by
        simp only [Y,r,map_mul,←Complex.exp_conj,map_div₀,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
        congr 2
        ring
      simp_rw [a]
      rw [intervalIntegral.integral_of_le p.lp.le,integral_conj,RCLike.norm_conj,
        ←intervalIntegral.integral_of_le p.lp.le]
      exact z
  unfold power coeff
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero,fourier_coe_apply,smul_eq_mul,Int.cast_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr p.lp)]
  have pl := p.lp
  apply pow_le_pow_left₀ (by positivity)
  rw [one_div,←div_eq_inv_mul,div_le_iff₀ p.lp]
  change ‖∫ s in 0..p.L,Y s‖ ≤ _
  linarith only [a]

end Slice

end

/-! ## The spectral estimates for the one-turn slice -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem angles (e : |p.n|=1) (b : p.t ≤ 14/25) :
    p.m ≤ 13/25*p.t ∧ ((99/50)*p.t)^2 ≤ p.Q := by
  have h := p.spectral_gap e p.angle_per p.dAngle p.cu p.angle_avg (p.first_angle e)
  rw [p.m2,p.t2] at h
  have z (j : ℤ) (i : |j|=1) : p.power p.u j ≤ (p.m^2/2)^2 := by
    have a : |(j:ℝ)| = 1 := by exact_mod_cast i
    have jn : j ≠ 0 := by intro y;subst j;norm_num at i
    rw [p.derivative_power e p.angle_per p.dAngle p.cu jn,←sq_abs,a,one_pow,one_mul]
    exact p.first_angle e j i
  have i := (p.spectral_gap e p.u_per p.du p.cv p.u_avg z).2
  rw [p.t2] at i
  change 4*p.t^2 ≤ p.Q+_ at i
  have q := Real.sqrt_nonneg p.Q
  have k := Real.sq_sqrt p.Q0
  obtain ⟨f,g,_⟩ := angle_bounds p.t0 b p.m0 (le_of_sq_le_sq h.1 p.t0)
    (by linarith only [h.2]) q (by linarith only [k,i])
  exact ⟨f,(pow_le_pow_left₀ (mul_nonneg (by norm_num) p.t0) g 2).trans_eq k⟩

end Slice

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.phase_error
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.angle_base
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.angle_tangent
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.first_angle
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.angles

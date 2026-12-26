import TurnCenterFlow.CurvatureForceTest

/-! # Projected force and the velocity estimate in physical units -/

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


def X (e : ℂ) (s : ℝ) := inner ℝ e (p.c.curve s)
def T (e : ℂ) (s : ℝ) := inner ℝ e (p.c.tangent s)
def N (e : ℂ) (s : ℝ) := inner ℝ e (I*p.c.tangent s)

theorem dX (e : ℂ) (s : ℝ) : HasDerivAt (p.X e) (p.T e s) s := by
  simpa only [X,T,inner_zero_left,add_zero] using!
    (hasDerivAt_const s e).inner ℝ (p.c.curve_deriv s)

theorem dT (e : ℂ) (s : ℝ) :
    HasDerivAt (p.T e) (p.c.curvature s * p.N e s) s := by
  have i : HasDerivAt p.c.tangent (p.c.curvature s • (I*p.c.tangent s)) s := p.c.tangent_deriv s
  simpa only [T,N,inner_zero_left,add_zero,real_inner_smul_right] using!
    (hasDerivAt_const s e).inner ℝ i

theorem dN (e : ℂ) (s : ℝ) :
    HasDerivAt (p.N e) (-(p.c.curvature s * p.T e s)) s := by
  have i : HasDerivAt (fun y => I*p.c.tangent y) ((-p.c.curvature s) • p.c.tangent s) s := by
    apply ((p.c.tangent_deriv s).const_mul I).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_neg,mul_left_comm I,←mul_assoc I,Complex.I_mul_I]
    ring
  simpa only [T,N,inner_zero_left,add_zero,real_inner_smul_right,neg_mul] using!
    (hasDerivAt_const s e).inner ℝ i

@[fun_prop] theorem cX (e : ℂ) : Continuous (p.X e) :=
  continuous_iff_continuousAt.mpr (fun s => (p.dX e s).continuousAt)
@[fun_prop] theorem cT (e : ℂ) : Continuous (p.T e) :=
  continuous_iff_continuousAt.mpr (fun s => (p.dT e s).continuousAt)
@[fun_prop] theorem cN (e : ℂ) : Continuous (p.N e) :=
  continuous_iff_continuousAt.mpr (fun s => (p.dN e s).continuousAt)

theorem Xper (e : ℂ) : Function.Periodic (p.X e) p.L := by
  intro s; simp only [L,X,p.c.curve_periodic s]
theorem Tper (e : ℂ) : Function.Periodic (p.T e) p.L := by
  intro s; simp only [L,T,p.c.tangent_periodic s]
theorem Nper (e : ℂ) : Function.Periodic (p.N e) p.L := by
  intro s; simp only [L,N,p.c.tangent_periodic s]

theorem Tlim (h : ‖e‖=1) (s : ℝ) : |p.T e s| ≤ 1 := by
  simpa only [T,h,p.c.tangent_unit,mul_one] using abs_real_inner_le_norm e (p.c.tangent s)

theorem Nlim (h : ‖e‖=1) (s : ℝ) : |p.N e s| ≤ 1 := by
  simpa only [N,h,norm_mul,Complex.norm_I,p.c.tangent_unit,mul_one] using!
    abs_real_inner_le_norm e (I*p.c.tangent s)

theorem frame (h : ‖e‖=1) (s : ℝ) : p.T e s^2+p.N e s^2=1 := by
  have i := congrArg (fun a : ℝ => a^2) (p.c.tangent_unit s)
  have j := congrArg (fun a : ℝ => a^2) h
  rw [T,N]
  change (p.c.tangent s * conj e).re^2 + (I*p.c.tangent s * conj e).re^2 = 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im]
  have a : Complex.normSq e*Complex.normSq (p.c.tangent s)=1 := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,i,j];norm_num
  simp only [Complex.normSq_apply] at a
  linear_combination a

end Slice

end

/-! ## Vanishing mean force and signed normal projection -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem T_avg (e : ℂ) : p.avg (p.T e) = 0 :=
  p.zero_deriv (p.Xper e) (p.dX e) (p.cT e)

theorem N_avg (e : ℂ) : p.avg (p.N e) = 0 := by
  let r (s : ℝ) := inner ℝ e (I*p.c.curve s)
  have per : Function.Periodic r p.L := by intro s; simp only [r,L,p.c.curve_periodic s]
  apply p.zero_deriv per _ (p.cN e)
  intro s
  simpa only [r,N,inner_zero_left,add_zero] using!
    (hasDerivAt_const s e).inner ℝ ((p.c.curve_deriv s).const_mul I)

theorem kN_avg (e : ℂ) : p.avg (fun s => p.c.curvature s * p.N e s)=0 :=
  p.zero_deriv (p.Tper e) (p.dT e) (by have := p.c.curvature_continuous;fun_prop)

theorem uN_avg (e : ℂ) : p.avg (fun s => p.u s*p.N e s)=0 := by
  have z (s) : p.u s*p.N e s =
      (1/p.rate)*(p.c.curvature s*p.N e s) - p.N e s := by unfold u;ring
  have := p.c.curvature_continuous
  rw [p.cong z,p.avg_sub (by fun_prop) (p.cN e),p.avg_mul,p.kN_avg,p.N_avg]
  ring

theorem force_normal (e : ℂ) :
    p.avg (fun s => p.c.force s * p.N e s) = 0 := by
  let S (s : ℝ) := (p.c.curvature s^2/2)*p.T e s + p.c.curvature₁ s*p.N e s
  have per : Function.Periodic S p.L := by
    intro s
    simp only [S,p.Tper e s,p.Nper e s,L,p.c.curvature_periodic s,p.c.curvature₁_periodic s]
  have := p.c.force_continuous
  apply p.zero_deriv per _ (by fun_prop)
  intro s
  apply (((((p.c.curvature_deriv s).pow 2).div_const 2).mul (p.dT e s)).add
    ((p.c.curvature₁_deriv s).mul (p.dN e s))).congr_deriv
  unfold ClosedFrenetCurve.force
  simp only [Pi.pow_apply]
  ring

def observable (e : ℂ) (s : ℝ) := p.u s*p.N e s

@[fun_prop] theorem observ_cont (e : ℂ) : Continuous (p.observable e) := p.cu.mul (p.cN e)

theorem obs_sq (h : ‖e‖=1) : p.avg (fun s => p.observable e s^2) ≤ p.t^2 := by
  rw [←p.t2]
  apply p.mono (by fun_prop) (by fun_prop)
  intro s
  rw [observable,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (p.Nlim h s) 2)

theorem obs_pair (h : ‖e‖=1) : |p.avg (fun s => p.observable e s*p.g s)| ≤ p.t^2 := by
  let z (s : ℝ) := p.u s^2*p.N e s
  have i (s) : p.observable e s*p.g s=3*(p.u s*p.N e s)-z s := by
    unfold observable g z;ring
  have cz : Continuous z := by unfold z;fun_prop
  rw [p.cong i,p.avg_sub (by fun_prop) cz,p.avg_mul,p.uN_avg,
    mul_zero,zero_sub,abs_neg,abs_le,←p.t2]
  constructor
  · rw [←neg_one_mul,←p.avg_mul]
    apply p.mono (by fun_prop) cz
    intro s
    unfold z
    rw [mul_comm (-1:ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (p.Nlim h s)).1 (sq_nonneg _)
  · exact p.mono cz (by fun_prop) fun s =>
      mul_le_of_le_one_right (sq_nonneg _) (abs_le.mp (p.Nlim h s)).2

end Slice

end

/-! ## Reflection of the normalized force in the integral pairing -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def B := p.avg (fun s => p.f s^2)
def G := p.avg (fun s => p.g s*p.f s)
def H (e : ℂ) := p.avg (fun s => p.observable e s*p.f s)
theorem B0 : 0 ≤ p.B := p.nn (fun _ => sq_nonneg _)

theorem reflection (h : ‖e‖=1) :
    2*p.G*|p.H e| ≤ p.B*(√(9+p.t^2)*p.t+p.t^2) := by
  let W (s) := 2*p.G*p.f s-p.B*p.g s
  have cw : Continuous W := by unfold W;fun_prop
  have w2 : p.avg (fun s => W s^2) = p.B^2*(9+p.t^2) := by
    have i (s) : W s^2 = (4*p.G^2)*p.f s^2-(4*p.G*p.B)*(p.g s*p.f s)+p.B^2*p.g s^2 := by
      unfold W;ring
    rw [p.cong i]
    simp (disch:=fun_prop) only [avg_add,avg_sub,avg_mul,g2]
    unfold G B
    ring
  have hf := p.cs cw (p.observ_cont e)
  rw [w2] at hf
  have zb := p.B0
  have zt := p.t0
  have i : |p.avg (fun s => W s*p.observable e s)| ≤ p.B*√(9+p.t^2)*p.t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact hf.trans (mul_le_mul_of_nonneg_left (p.obs_sq h) (by positivity))
  have j (s) : W s*p.observable e s =
      (2*p.G)*(p.observable e s*p.f s)-p.B*(p.observable e s*p.g s) := by unfold W; ring
  rw [p.cong j,p.avg_sub (by fun_prop) (by fun_prop),p.avg_mul,p.avg_mul] at i
  change |2*p.G*p.H e - p.B*_| ≤ _ at i
  have w := abs_sub_le (2*p.G*p.H e) (p.B*p.avg (fun s => p.observable e s*p.g s)) 0
  rw [sub_zero,sub_zero,abs_mul p.B,abs_of_nonneg zb,abs_mul (2*p.G)] at w
  linarith only [i,w,mul_le_mul_of_nonneg_left (p.obs_pair h) zb,
    mul_le_mul_of_nonneg_right (le_abs_self (2*p.G)) (abs_nonneg (p.H e))]

end Slice

end

/-! ## The two projected mobility bounds -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def SpeedBound (b : ℝ) := ∀ e : ℂ, ‖e‖=1 →
  (1+p.t^2)^2*|p.H e| ≤ b*p.B

theorem many_speed (b : p.t≤23/100) (a : |p.n| *p.t^2 ≤ 5/4) :
    p.SpeedBound (23/20*p.t) := by
  intro e he
  have t0 := p.t0
  have d := p.B0
  have i : √(9+p.t^2) ≤ 301/100 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith only [pow_le_pow_left₀ t0 b 2]⟩
  have z : 3*(1+p.t^2)*|p.H e| ≤ p.B*(301/100*p.t+p.t^2) := by
    have u : 3/2*(1+p.t^2) ≤ p.G := p.many_force a
    linarith only [p.reflection he,mul_le_mul_of_nonneg_right u (abs_nonneg (p.H e)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i t0) d]
  have f : (1+p.t^2)*(301/100+p.t) ≤ 3*(23/20) := by
    linarith only [mul_le_mul (add_le_add_right (pow_le_pow_left₀ t0 b 2) 1)
      (add_le_add_right b (301/100)) (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left z (show 0≤1+p.t^2 by positivity),
    mul_le_mul_of_nonneg_right f (show 0≤p.B*p.t by positivity)]

theorem one_speed (e : |p.n| = 1) (b : p.t ≤ 14/25)
    (d : ((99/50)*p.t)^2 ≤ p.Q) : p.SpeedBound (13/25) := by
  intro w hw
  have t0 := p.t0
  have y := p.B0
  have i : √(9+p.t^2) ≤ 153/50 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [pow_le_pow_left₀ t0 b 2]⟩
  have z : (3+12*p.t^2)*|p.H w| ≤ p.B*(153/50*p.t+p.t^2) := by
    have u : 3/2+6*p.t^2 ≤ p.G := p.one_force e b d
    linarith only [p.reflection hw,mul_le_mul_of_nonneg_right u (abs_nonneg (p.H w)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i t0) y]
  apply le_of_mul_le_mul_left (a:=3+12*p.t^2) _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (1+p.t^2)),
    mul_le_mul_of_nonneg_right (mobility_bound t0 b) y]

end Slice

end

/-! ## A dimensional estimate for the derivative of the curvature center -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def flux (e : ℂ) := ∫ s in 0..p.L, p.c.curvature s*p.c.force s*p.N e s
def center (e : ℂ) := (∫ s in 0..p.L, p.c.curvature s*p.X e s)/(2*π*p.n)
def radius := 2*π*|p.n|/(2*p.c.energy)

theorem radius_pos : 0 < p.radius :=
  div_pos (mul_pos (by positivity) (abs_pos.mpr p.nz)) (by have := p.c.energy_pos;positivity)

theorem radius_id : |p.rate| * (1+p.t^2)*p.radius = 1 := by
  rw [radius,p.bending,←p.abs_wL,←sq_abs p.rate]
  have := p.lp
  have := abs_pos.mpr p.wn
  field_simp

theorem center_avg (e : ℂ) :
    p.center e = p.avg (fun s => p.X e s+p.u s*p.X e s) := by
  have i (s) : p.c.curvature s*p.X e s=p.rate*(p.X e s+p.u s*p.X e s) := by
    rw [p.ku];ring
  rw [center,p.mass,p.cong i,p.avg_mul,←p.wL]
  field_simp [p.wn,p.lp.ne']

theorem flux_id (e : ℂ) : p.flux e=p.L*p.rate^4*p.H e := by
  have i (s) : p.c.curvature s*p.c.force s*p.N e s =
      p.rate^4*(p.observable e s*p.f s)+p.rate*(p.c.force s*p.N e s) := by
    unfold observable f u
    field_simp [p.wn]
    ring
  have := p.c.force_continuous
  rw [flux,p.mass,p.cong i,p.avg_add (by fun_prop) (by fun_prop),p.avg_mul,p.avg_mul,
    p.force_normal,mul_zero,add_zero,H,mul_assoc]

theorem speed_physical (s : p.SpeedBound b) (h : ‖e‖=1) :
    |(-2*p.flux e)/(2*π*p.n)| ≤ b*((2*π*|p.n|)*2*p.c.dissipation/(2*p.c.energy)^2) := by
  rw [abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_mul (2*π),abs_of_pos (by positivity : 0<2*π),←p.abs_wL,p.flux_id,p.dissipation,
    p.bending,abs_mul,abs_mul,abs_of_pos p.lp,abs_of_nonneg (by positivity : 0≤p.rate^4)]
  have hp := abs_pos.mpr p.wn
  have lp := p.lp
  rw [←abs_of_nonneg (show 0≤p.rate^4 by positivity),abs_pow,←sq_abs p.rate,
    ←abs_of_nonneg (show 0≤p.rate^6 by positivity),abs_pow]
  field_simp
  have k := s e h
  unfold B at k
  linarith only [k]

end Slice

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.frame
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.force_normal
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.obs_pair
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.reflection
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.many_speed
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.one_speed
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.speed_physical

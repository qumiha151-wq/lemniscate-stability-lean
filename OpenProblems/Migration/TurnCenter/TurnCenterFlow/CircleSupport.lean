import TurnCenterFlow.PhaseCancellation

/-! # Support about the actual curvature center using a centered primitive -/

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


theorem kernel_sq (a : ℝ) :
    (∫ s in a..a+p.L, (s-(a+p.L/2))^2) = p.L^3/12 := by
  have d (s : ℝ) : HasDerivAt (fun x => (x-(a+p.L/2))^3/3) ((s-(a+p.L/2))^2) s := by
    apply ((((hasDerivAt_id' s).sub_const (a+p.L/2)).pow 3).div_const 3).congr_deriv
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => d s) (by apply Continuous.intervalIntegrable;fun_prop)]
  ring

theorem avg_sq {w d : ℝ → ℝ} (per : Function.Periodic w p.L)
    (der : ∀ s, HasDerivAt w (d s) s) (cd : Continuous d)
    (pd : Function.Periodic d p.L) (a : ℝ) :
    (w a-p.avg w)^2 ≤ p.L^2/12*p.avg (fun s => d s^2) := by
  have cw := continuous_iff_continuousAt.mpr (fun s => (der s).continuousAt)
  let f (s) := s-(a+p.L/2)
  have cf : Continuous f := by unfold f;fun_prop
  have h (s : ℝ) : HasDerivAt (fun y => f y*w y) (w s+f s*d s) s := by
    apply (((hasDerivAt_id' s).sub_const (a+p.L/2)).mul (der s)).congr_deriv
    unfold f;ring
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=a+p.L)
    (fun s _ => h s) (by apply Continuous.intervalIntegrable;fun_prop)
  rw [intervalIntegral.integral_add (cw.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable;fun_prop),per a,per.intervalIntegral_add_eq a 0,
    zero_add,p.mass w] at i
  have j : (∫ s in a..a+p.L, f s*d s)=p.L*(w a-p.avg w) := by
    unfold f at *
    linarith only [i]
  have l := p.lp
  have b := LengthGrowth.interval_integral_mul_sq_le cf cd (show a≤a+p.L by linarith)
  have q : Function.Periodic (fun s => d s^2) p.L := by intro s;simp only [pd s]
  rw [j,q.intervalIntegral_add_eq a 0,zero_add,p.mass (fun s => d s^2)] at b
  unfold f at b
  rw [p.kernel_sq] at b
  apply le_of_mul_le_mul_left (a:=p.L^2) _ (by positivity)
  linarith only [b]

theorem avg_bound_one {w d : ℝ → ℝ} (e : |p.n|=1) (per : Function.Periodic w p.L)
    (der : ∀ s, HasDerivAt w (d s) s) (cd : Continuous d)
    (pd : Function.Periodic d p.L)
    (b : ∀ s, |d s| ≤ |p.rate| * |p.angle s|) (a : ℝ) :
    |w a-p.avg w| ≤ (91/50)*p.m := by
  have z : p.avg (fun s => d s^2) ≤ p.rate^2*p.m^2 := by
    rw [←p.m2,←p.avg_mul]
    apply p.mono (by fun_prop) (by fun_prop)
    intro s
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (b s) 2
  have := p.m0
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (p.avg_sq per der cd pd a).trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans ?_)
  rw [show p.L^2/12*(p.rate^2*p.m^2)=(|p.rate| *p.L)^2/12*p.m^2 by
    rw [mul_pow,sq_abs];ring,p.abs_wL,e]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2)
    (sq_nonneg p.m),sq_nonneg p.m]

end Slice

end

/-! ## The unit reference circle and comparison with its tangent -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def circle (s : ℝ) : ℂ := (-p.sign:ℝ) • (I*p.base s)
def component (e : ℂ) (s : ℝ) := inner ℝ e (p.circle s)
def reference (e : ℂ) (s : ℝ) := inner ℝ e (p.base s)

theorem dCircle (s : ℝ) :
    HasDerivAt p.circle (|p.rate| • p.base s) s := by
  apply (((p.dBase s).const_mul I).const_smul (-p.sign)).congr_deriv
  have i : p.sign*p.rate=|p.rate| := by
    unfold sign;rw [div_mul_eq_mul_div,←sq,←sq_abs]
    field_simp [abs_ne_zero.mpr p.wn]
  rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_neg]
  have j : (p.sign:ℂ)*p.rate=((|p.rate|:ℝ):ℂ) := by exact_mod_cast i
  rw [←j]
  linear_combination -((p.sign:ℂ)*p.rate*p.base s)*Complex.I_sq

theorem dComponent (e : ℂ) (s : ℝ) :
    HasDerivAt (p.component e) (|p.rate| *p.reference e s) s := by
  simpa only [component,reference,inner_zero_left,add_zero,real_inner_smul_right] using!
    (hasDerivAt_const s e).inner ℝ (p.dCircle s)

@[fun_prop] theorem component_cont (e : ℂ) : Continuous (p.component e) :=
  continuous_iff_continuousAt.mpr (fun s => (p.dComponent e s).continuousAt)

@[fun_prop] theorem ref_cont (e : ℂ) : Continuous (p.reference e) :=
  continuous_const.inner p.base_cont

theorem component_mean (e : ℂ) : p.avg (p.component e)=0 := by
  have h : (∫ s in 0..p.L, p.circle s) = 0 := by
    unfold circle
    rw [intervalIntegral.integral_smul,intervalIntegral.integral_const_mul,p.base_avg,
      mul_zero,smul_zero]
  have c := continuous_iff_continuousAt.mpr (fun s => (p.dCircle s).continuousAt)
  change (∫ s in 0..p.L, innerSL ℝ e (p.circle s))/p.L = 0
  rw [(innerSL ℝ e).intervalIntegral_comp_comm (c.intervalIntegrable _ _),h,map_zero,zero_div]

theorem circle_hit (h : ‖e‖=1) : ∃ a, p.component e a=1 := by
  let z : ℂ := (-p.sign:ℝ) • (I*p.base 0)
  have i : ‖z‖=1 := by
    simp only [z,norm_smul,norm_mul,norm_neg,Real.norm_eq_abs,p.sign_abs,p.base_norm,
      Complex.norm_I,mul_one]
  have nz := norm_ne_zero_iff.mp (show ‖z‖≠0 by rw [i];norm_num)
  refine ⟨(e/z).arg/p.rate,?_⟩
  have j := Complex.norm_mul_exp_arg_mul_I (e/z)
  rw [norm_div,h,i,div_one,Complex.ofReal_one,one_mul] at j
  have v : p.circle ((e/z).arg/p.rate) = e := by
    rw [circle,p.solve,show (p.rate:ℂ)*I*↑((e/z).arg/p.rate)=((e/z).arg:ℂ)*I by
      rw [Complex.ofReal_div];field_simp [show (p.rate:ℂ)≠0 by exact_mod_cast p.wn],j]
    rw [←mul_assoc,←smul_mul_assoc]
    exact mul_div_cancel₀ e nz
  rw [component,v,real_inner_self_eq_norm_sq,h,one_pow]

theorem tangent_diff (h : ‖e‖=1) (s : ℝ) : |p.T e s-p.reference e s| ≤ |p.angle s| := by
  rw [T,reference,←inner_sub_right]
  apply (abs_real_inner_le_norm _ _).trans
  rw [p.frame_eq s,←mul_sub_one,norm_mul,h,p.base_norm,one_mul,one_mul]
  exact chord_bound _

end Slice

end

/-! ## A support point relative to the ordinary mean -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem mean_point (i : |p.n|=1) (h : ‖e‖=1) :
    ∃ a, 1-(91/50)*p.m ≤ |p.rate| *(p.X e a-p.avg (p.X e)) := by
  let w (s) := |p.rate| *p.X e s-p.component e s
  let d (s) := |p.rate| *(p.T e s-p.reference e s)
  have der (s) : HasDerivAt w (d s) s := by
    apply (((p.dX e s).const_mul |p.rate|).sub (p.dComponent e s)).congr_deriv
    unfold d;ring
  have pw : Function.Periodic w p.L := by
    intro s;simp only [w,component,circle,p.Xper e s,p.base_per s]
  have pd : Function.Periodic d p.L := by
    intro s;simp only [d,reference,p.Tper e s,p.base_per s]
  obtain ⟨a,ha⟩ := p.circle_hit h
  have z := p.avg_bound_one i pw der (by unfold d;fun_prop) pd (fun s => by
    unfold d
    rw [abs_mul,abs_abs]
    exact mul_le_mul_of_nonneg_left (p.tangent_diff h s) (abs_nonneg _)) a
  unfold w at z
  rw [p.avg_sub (by fun_prop) (p.component_cont _),p.avg_mul,p.component_mean,ha] at z
  exact ⟨a,by linarith only [(abs_le.mp z).1]⟩

theorem mean_to_center (h : ‖e‖=1) :
    |p.rate| *(p.center e-p.avg (p.X e)) ≤ p.m^2/2 := by
  have g (s) : HasDerivAt (fun y => p.angle y*p.X e y)
      (p.rate*(p.u s*p.X e s)+p.angle s*p.T e s) s := by
    apply ((p.dAngle s).mul (p.dX e s)).congr_deriv
    ring
  have a := p.zero_deriv (g:=fun y => p.angle y*p.X e y)
    (by intro s; simp only [p.angle_per s,p.Xper e s]) g (by fun_prop)
  rw [p.avg_add (by fun_prop) (by fun_prop),p.avg_mul] at a
  rw [p.center_avg,p.avg_add (p.cX e) (by fun_prop),add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg p.rate)).trans
  rw [←abs_mul,eq_neg_of_add_eq_zero_left a,abs_neg,avg,abs_div,abs_of_pos p.lp,
    div_le_iff₀ p.lp]
  let F (s) := p.c.tangent s*(p.angle s:ℂ)
  have c := continuous_iff_continuousAt.mpr (fun s => (p.c.tangent_deriv s).continuousAt)
  have cf : Continuous F := by unfold F;fun_prop
  have m (s) : p.angle s*p.T e s=innerSL ℝ e (F s) := by
    rw [T,innerSL_apply_apply,←real_inner_smul_right,Complex.real_smul,mul_comm]
  simp_rw [m]
  rw [(innerSL ℝ e).intervalIntegral_comp_comm (cf.intervalIntegrable _ _),innerSL_apply_apply]
  apply (abs_real_inner_le_norm _ _).trans
  rw [h,one_mul]
  unfold F
  linarith only [p.angle_tangent]

end Slice

end

/-! ## From the quadratic center error to the stated support radius -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem support_margin {t z : ℝ} (t0 : 0≤t) (t1 : t≤14/25)
    (z0 : 0≤z) (z1 : z≤13/25*t) :
    27/50 ≤ (1+t^2)*(1-91/50*z-z^2/2) := by
  have h : 0≤1+t^2 := by positivity
  have f := mul_le_mul_of_nonneg_right t1 (sq_nonneg t)
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 t1 2) (sq_nonneg t)
  have a := sq_nonneg (t-14/25)
  linarith only [mul_le_mul_of_nonneg_left z1 h,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 z1 2) h,f,j,a,t1]

theorem one_support (i : |p.n|=1) (b : p.t ≤ 14/25) : p.Support (27/50) := by
  intro e he
  obtain ⟨a,j⟩ := p.mean_point i he
  have h := p.mean_to_center he
  have v := support_margin p.t0 b p.m0 (p.angles i b).1
  have z : 1-91/50*p.m-p.m^2/2 ≤ |p.rate| *(p.X e a-p.center e) := by
    linarith only [j,h]
  have q := v.trans (mul_le_mul_of_nonneg_left z (by positivity))
  have r := congrArg (fun x : ℝ => x*(p.X e a-p.center e)) p.radius_id
  exact ⟨a,by linarith only [mul_le_mul_of_nonneg_right q p.radius_pos.le,r]⟩

end Slice

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.avg_sq
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.avg_bound_one
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.circle_hit
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.tangent_diff
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.mean_point
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.mean_to_center
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.one_support

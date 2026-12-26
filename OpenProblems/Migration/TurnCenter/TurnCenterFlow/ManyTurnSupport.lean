import TurnCenterFlow.SignedMobility

/-! # Directional width and support for signed multiple turning -/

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


theorem avg_bound {w : ℝ → ℝ} (cw : Continuous w) (h : ∀ s, |w s| ≤ |p.u s|) :
    |p.avg w| ≤ p.t := by
  have i := p.cs (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const) cw
  simp only [one_mul,one_pow,p.avg_c] at i
  apply le_of_sq_le_sq _ p.t0
  rw [sq_abs,←p.t2]
  exact i.trans (p.mono (by fun_prop) (by fun_prop) (fun s =>
    by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h s) 2))

theorem peak (e : ℂ) : ∃ a ∈ Icc 0 p.L, ∀ s, p.X e s ≤ p.X e a := by
  obtain ⟨a,ha,j⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.lp.le) (p.cX e).continuousOn
  refine ⟨a,ha,fun s => ?_⟩
  obtain ⟨r,hr,eq⟩ := (p.Xper e).exists_mem_Ico₀ p.lp s
  exact le_trans eq.le (j (mem_Icc_of_Ico hr))

theorem half_bound {z d : ℝ → ℝ} (per : Function.Periodic z p.L)
    (der : ∀ y, HasDerivAt z (d y) y) (cd : Continuous d)
    (amp : ∀ y, |d y| ≤ |p.rate| * |p.u y|) (a b : ℝ) :
    |z a-z b| ≤ π*|p.n| *p.t := by
  let w (y) := |p.rate| * |p.u y|
  have cw : Continuous w := by unfold w;fun_prop
  have step (l r : ℝ) (i : l≤r) : |z r-z l| ≤ ∫ y in l..r, w y := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => der y) (cd.intervalIntegrable l r)]
    rw [←Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le i
      (Filter.Eventually.of_forall (fun y _ => by simpa only [Real.norm_eq_abs] using amp y))
      (cw.intervalIntegrable l r)
  have total : (∫ y in 0..p.L,w y) ≤ 2*π*|p.n| *p.t := by
    have i := (le_abs_self _).trans (p.avg_bound p.cu.abs (fun s => by rw [abs_abs]))
    unfold w
    rw [p.mass,p.avg_mul,←p.abs_wL,←mul_assoc,mul_comm p.L]
    exact mul_le_mul_of_nonneg_left i (mul_nonneg (abs_nonneg _) p.lp.le)
  have ordered (l r : ℝ) (i : l≤r) (j : r≤l+p.L) :
      |z l-z r| ≤ π*|p.n| *p.t := by
    have u := add_le_add (step l r i) (step r (l+p.L) j)
    have v : Function.Periodic w p.L := by intro s; simp only [w,p.u_per s]
    rw [per l,abs_sub_comm (z r),intervalIntegral.integral_add_adjacent_intervals
      (cw.intervalIntegrable _ _) (cw.intervalIntegrable _ _),v.intervalIntegral_add_eq l 0,zero_add] at u
    linarith only [u,total]
  obtain ⟨l,hl,el⟩ := per.exists_mem_Ico₀ p.lp a
  obtain ⟨r,hr,er⟩ := per.exists_mem_Ico₀ p.lp b
  have eq : |z a-z b|=|z l-z r| := by rw [el,er]
  rw [eq]
  rcases le_total l r with i | i
  · exact ordered _ _ i (by linarith [hl.1,hr.2])
  · rw [abs_sub_comm]
    exact ordered _ _ i (by linarith [hr.1,hl.2])

end Slice

end

/-! ## The oriented normal and the width bound -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def sign := p.rate/|p.rate|
def V (e : ℂ) (s : ℝ) := p.sign*p.N e s
theorem sign_abs : |p.sign|=1 := by rw [sign,abs_div,abs_abs,div_self (abs_ne_zero.mpr p.wn)]
theorem signed_rate : |p.rate| *p.sign=p.rate := by
  rw [sign,mul_div_cancel₀ _ (abs_ne_zero.mpr p.wn)]

theorem dV (e : ℂ) (s : ℝ) :
    HasDerivAt (p.V e) (-|p.rate| *(1+p.u s)*p.T e s) s := by
  apply ((p.dN e s).const_mul p.sign).congr_deriv
  rw [p.ku,sign]
  field_simp [abs_ne_zero.mpr p.wn]
  nlinarith only [congrArg (fun z : ℝ => z*((1+p.u s)*p.T e s)) (sq_abs p.rate)]
theorem dT' (e : ℂ) (s : ℝ) :
    HasDerivAt (p.T e) (|p.rate| *(1+p.u s)*p.V e s) s := by
  apply (p.dT e s).congr_deriv
  rw [p.ku,V]
  linear_combination -((1+p.u s)*p.N e s) * p.signed_rate
@[fun_prop] theorem cV (e : ℂ) : Continuous (p.V e) := continuous_const.mul (p.cN e)
theorem Vlim (h : ‖e‖=1) (s : ℝ) : |p.V e s|≤1 := by
  rw [V,abs_mul,p.sign_abs,one_mul]
  exact p.Nlim h s

theorem width (h : ‖e‖=1) (a b : ℝ) :
    |p.rate| *(p.X e a-p.X e b) ≤ 2+π*(|p.n| *p.t) := by
  let z (s) := |p.rate| *p.X e s+p.V e s
  let d (s) := -|p.rate| *p.u s*p.T e s
  have per : Function.Periodic z p.L := by
    intro s;simp only [z,V,p.Xper e s,p.Nper e s]
  have der (s) : HasDerivAt z (d s) s := by
    apply (((p.dX e s).const_mul |p.rate|).add (p.dV e s)).congr_deriv
    unfold d;ring
  have amp (s) : |d s|≤|p.rate| * |p.u s| := by
    unfold d
    rw [abs_mul,abs_mul,abs_neg,abs_abs]
    exact mul_le_of_le_one_right (by positivity) (p.Tlim h s)
  have i := (le_abs_self _).trans (p.half_bound per der (by unfold d;fun_prop) amp a b)
  unfold z at i
  linarith only [i,(abs_le.mp (p.Vlim h a)).1,(abs_le.mp (p.Vlim h b)).2]

end Slice

end

/-! ## A lower bound on the projected tangent variance -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem Vper (e : ℂ) : Function.Periodic (p.V e) p.L := by
  intro s;simp only [V,p.Nper e s]
theorem Vframe (h : ‖e‖=1) (s : ℝ) : p.T e s^2+p.V e s^2=1 := by
  rw [V,mul_pow,←sq_abs p.sign,p.sign_abs,one_pow,one_mul,p.frame h]

theorem tangent (h : ‖e‖=1) : (1-p.t)/2 ≤ p.avg (fun s => p.T e s^2) := by
  let q (s) := 2*p.T e s^2-1
  have cq : Continuous q := by unfold q;fun_prop
  have d (s) : HasDerivAt (fun y => p.T e y * p.V e y)
      (-|p.rate| *(q s+p.u s*q s)) s := by
    apply ((p.dT' e s).mul (p.dV e s)).congr_deriv
    unfold q
    linear_combination (|p.rate| *(1+p.u s)) * p.Vframe h s
  have j := p.zero_deriv (g:=fun y => p.T e y*p.V e y)
    (by intro s;simp only [p.Tper e s,p.Vper e s]) d (by fun_prop)
  rw [p.avg_mul,p.avg_add cq (by fun_prop)] at j
  have m := (mul_eq_zero.mp j).resolve_left (neg_ne_zero.mpr (abs_ne_zero.mpr p.wn))
  have b := p.avg_bound (w:=fun s => p.u s*q s) (by fun_prop) (fun s => by
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    unfold q
    exact abs_le.mpr ⟨by linarith only [sq_nonneg (p.T e s)],
      by linarith only [p.Vframe h s,sq_nonneg (p.V e s)]⟩)
  have v : p.avg q=2*p.avg (fun s => p.T e s^2)-1 := by
    unfold q
    rw [p.avg_sub (by fun_prop) continuous_const,p.avg_mul,p.avg_c]
  linarith only [m,v,le_abs_self (p.avg (fun s => p.u s*q s)),b]

end Slice

end

/-! ## The signed height about the curvature center -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def gap (e : ℂ) (a s : ℝ) := |p.rate| *(p.X e a-p.X e s)
@[fun_prop] theorem gap_cont (e : ℂ) (a : ℝ) : Continuous (p.gap e a) := by
  unfold gap;fun_prop

theorem gap_avg (e : ℂ) (a : ℝ) :
    p.avg (fun s => p.gap e a s*(1+p.u s)) = |p.rate| *(p.X e a-p.center e) := by
  have i (s) : p.gap e a s*(1+p.u s) =
      |p.rate| *((p.X e a+p.X e a*p.u s)-(p.X e s+p.u s*p.X e s)) := by
    unfold gap;ring
  rw [p.cong i,p.avg_mul,p.avg_sub (by fun_prop) (by fun_prop),
    p.avg_add continuous_const (by fun_prop),p.avg_mul,p.u_avg,p.avg_c,p.center_avg]
  ring

theorem gap_pair (e : ℂ) (a : ℝ) :
    p.avg (fun s => p.gap e a s*(1+p.u s)*p.V e s)=p.avg (fun s => p.T e s^2) := by
  have d (s) : HasDerivAt (fun y => p.gap e a y*p.T e y)
      (|p.rate| *(p.gap e a s*(1+p.u s)*p.V e s-p.T e s^2)) s := by
    apply ((((p.dX e s).const_sub (p.X e a)).const_mul |p.rate|).mul (p.dT' e s)).congr_deriv
    unfold gap;ring
  have j := p.zero_deriv (g:=fun y => p.gap e a y*p.T e y)
    (by intro s;simp only [gap,p.Xper e s,p.Tper e s]) d (by fun_prop)
  rw [p.avg_mul,p.avg_sub (by fun_prop) (by fun_prop)] at j
  exact sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (abs_ne_zero.mpr p.wn))

theorem height (h : ‖e‖=1) (m : ∀ s, p.X e s ≤ p.X e a) :
    p.avg (fun s => p.T e s^2)-(2+π*(|p.n| *p.t))*p.t^2/2 ≤
      |p.rate| *(p.X e a-p.center e) := by
  let W := 2+π*(|p.n| *p.t)
  have b (s) : p.gap e a s*(1+p.u s)*p.V e s-(W/2)*p.u s^2 ≤
      p.gap e a s*(1+p.u s) := by
    have i := signed_gap (n:=1) (r:=p.gap e a s) (w:=W) (u:=p.u s)
      zero_lt_one (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (m s)))
      (p.width h a s) (abs_le.mp (p.Vlim h s)).1 (abs_le.mp (p.Vlim h s)).2
    linarith only [i]
  have z := p.mono (by fun_prop) (by fun_prop) b
  rw [p.avg_sub (by fun_prop) (by fun_prop),p.avg_mul (W/2),p.t2,p.gap_pair,p.gap_avg] at z
  unfold W at z
  linarith only [z]

end Slice

end

/-! ## Preserving the initial mobility constant in the support margin -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def Support (d : ℝ) := ∀ e : ℂ, ‖e‖=1 → ∃ s, p.center e+d*p.radius ≤ p.X e s

theorem many_support {t₀ : ℝ} (d : p.t ≤ t₀)
    (b : WidthCap t₀ (|p.n| *t₀^2)) :
    p.Support (23/20*t₀+1/50) := by
  intro e he
  obtain ⟨a,_,ha⟩ := p.peak e
  have i := (sub_le_sub (p.tangent he)
    (show (2+π*(|p.n| *p.t))*p.t^2/2 ≤ (2+π*(|p.n| *t₀))*t₀^2/2 by
      have := p.t0;have m := p.t0.trans d;gcongr)).trans (p.height he ha)
  have z : 23/20*t₀+1/50 ≤ |p.rate| *(p.X e a-p.center e) := by
    linarith only [i,d,b.2.2]
  have m := p.t0.trans d
  refine ⟨a,?_⟩
  have j := mul_le_mul_of_nonneg_right z p.radius_pos.le
  have u : 0 ≤ |p.rate| *(p.X e a-p.center e) := by linarith only [z,m]
  have v := mul_nonneg (mul_nonneg u p.radius_pos.le) (sq_nonneg p.t)
  have r := congrArg (fun x : ℝ => x*(p.X e a-p.center e)) p.radius_id
  linarith only [r,j,v]

end Slice

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.half_bound
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.width
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.tangent
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.gap_pair
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.height
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.many_support

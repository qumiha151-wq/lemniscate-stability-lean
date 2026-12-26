import LengthGrowth.LongChords.PhaseLoss

/-! # Periodic interval averages and weighted Cauchy estimates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {P b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

def avg (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (∫ y in x..x+h,f y)/h
def secant (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+h)-f x)/h
def total (f : ℝ → ℝ) := ∫ x in 0..1,f x
def Periodic (f : ℝ → ℝ) := Function.Periodic f 1

theorem shifted (f : ℝ → ℝ) (x h : ℝ) :
    (∫ y in x..x+h,f y)=(∫ y in 0..h,f (x+y)) := by
  rw [intervalIntegral.integral_comp_add_left,add_zero]

theorem avg_mon (p : 0<h) (i : Continuous f) (j : Continuous g)
    (e : ∀ y∈Icc x (x+h),f y≤g y) : avg h f x≤avg h g x :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by linarith)
    (i.intervalIntegrable _ _) (j.intervalIntegrable _ _) e) p.le

theorem avg_abs (p : 0<h) (f : ℝ → ℝ) (x : ℝ) : |avg h f x|≤avg h (fun y => |f y|) x := by
  unfold avg
  rw [abs_div,abs_of_pos p]
  apply div_le_div_of_nonneg_right _ p.le
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
    (μ:=volume) (f:=f) (show x≤x+h by linarith)

theorem avg_const (p : 0<h) (m x : ℝ) : avg h (fun _ => m) x=m := by
  rw [avg,intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

theorem avg_diff (i : Continuous f) (j : Continuous g) (x h : ℝ) :
    avg h f x-avg h g x=avg h (fun y => f y-g y) x := by
  unfold avg
  rw [intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),sub_div]

theorem avg_close (p : 0<h) (i : Continuous f) (e : ∀ y∈Icc x (x+h),|f y-m|≤c) :
    |avg h f x-m|≤c := by
  have k := (avg_abs p (fun y => f y-m) x).trans
    (avg_mon p (i.sub (continuous_const (y:=m))).abs (continuous_const (y:=c)) e)
  simp only [avg_const p] at k
  rw [←avg_diff i continuous_const,avg_const p] at k
  exact k

end Recovery

end

/-! ## Primitive formulas for a moving integration interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {P b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ y in 0..x,f y

theorem prime (i : Continuous f) (x) : HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (i.intervalIntegrable _ _) i.aestronglyMeasurable.stronglyMeasurableAtFilter
    i.continuousAt

theorem prim_cont (i : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun x => (prime i x).continuousAt

theorem by_prim (i : Continuous f) (x y) : (∫ z in x..y,f z)=prim f y-prim f x :=
  (intervalIntegral.integral_interval_sub_left (i.intervalIntegrable _ _)
    (i.intervalIntegrable _ _)).symm

theorem avg_prime (i : Continuous f) (x h) : HasDerivAt (avg h f) (secant h f x) x := by
  simp only [show avg h f=(fun y => (prim f (y+h)-prim f y)/h) by
    funext y;rw [avg,by_prim i]]
  have k := (prime i (x+h)).comp x ((hasDerivAt_id' x).add_const h)
  simp only [mul_one] at k
  exact (k.fun_sub (prime i x)).div_const _

theorem avg_cont (i : Continuous f) (h) : Continuous (avg h f) :=
  continuous_iff_continuousAt.mpr fun x => (avg_prime i x h).continuousAt

theorem secant_cont (i : Continuous f) (h) : Continuous (secant h f) :=
  ((i.comp (continuous_id.add continuous_const)).sub i).div_const _

theorem secant_avg (i : Continuous g) (d : ∀ x,HasDerivAt f (g x) x) (h : ℝ) :
    secant h f=avg h g := by
  funext x
  rw [secant,avg,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d x) (i.intervalIntegrable _ _)]

theorem avg_per (u : Periodic f) (h) : Periodic (avg h f) := by
  intro x
  unfold avg
  rw [shifted f,shifted f x]
  simp only [add_right_comm x 1,u _]

end Recovery

end

/-! ## Periodic averages preserve the full integral -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {P b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

theorem total_shift (u : Periodic f) (a : ℝ) : total (fun x => f (x+a))=total f := by
  unfold total
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 a]
  simpa only [zero_add] using (show Function.Periodic f 1 from u).intervalIntegral_add_eq a 0

theorem total_diff (i : Continuous f) (j : Continuous g) :
    total (fun x => f x-g x)=total f-total g :=
  intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _)

theorem total_add (i : Continuous f) (j : Continuous g) :
    total (fun x => f x+g x)=total f+total g :=
  intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _)

theorem total_scale (a : ℝ) (f : ℝ → ℝ) :
    total (fun x => a*f x)=a*total f := intervalIntegral.integral_const_mul _ _

theorem total_const (a : ℝ) : total (fun _ => a)=a := by simp [total]

theorem total_mon (i : Continuous f) (j : Continuous g) (k : ∀ x,f x≤g x) :
    total f≤total g := intervalIntegral.integral_mono_on zero_le_one
    (i.intervalIntegrable _ _) (j.intervalIntegrable _ _) (fun x _ => k x)

theorem total_abs (f : ℝ → ℝ) : |total f|≤total (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs,total] using intervalIntegral.norm_integral_le_integral_norm
    (μ:=volume) (f:=f) (a:=0) (b:=1) zero_le_one

theorem total_avg (p : 0<h) (i : Continuous f) (u : Periodic f) :
    total (avg h f)=total f := by
  have d := prim_cont i
  have l (s) : prim f (s+1)-prim f s=total f := by
    rw [←by_prim i]
    simpa only [zero_add,total] using (show Function.Periodic f 1 from u).intervalIntegral_add_eq s 0
  have c (s : ℝ) : Continuous (fun x => prim f (x+s)) := d.comp (continuous_id.add continuous_const)
  have g := intervalIntegral.integral_congr (μ:=volume) (a:=0) (b:=h)
    (show EqOn (fun s => prim f (s+1)-prim f s) (fun _ => total f) _ from fun s _ => l s)
  rw [intervalIntegral.integral_sub ((c 1).intervalIntegrable _ _)
    (d.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,zero_add] at g
  unfold total avg
  simp only [by_prim i]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((c h).intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,zero_add,div_eq_iff p.ne']
  simp only [by_prim d,add_comm h 1] at g ⊢
  unfold total at g
  rw [by_prim i] at g
  linarith only [g]

end Recovery

end

/-! ## Local Cauchy estimates with a nonuniform arclength weight -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {P b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

theorem avg_scale (h x m : ℝ) (f : ℝ → ℝ) :
    avg h (fun t => m*f t) x=m*avg h f x := by
  unfold avg
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem avg_add (i : Continuous f) (j : Continuous g) (h x) :
    avg h (fun t => f t+g t) x=avg h f x+avg h g x := by
  unfold avg
  rw [intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),add_div]

theorem avg_nonneg (p : 0<h) (e : ∀ y,0≤f y) (x) : 0≤avg h f x :=
  div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun y _ => e _)) p.le

theorem local_mass (p : 0<h) (i : Continuous f) (e : ∀ y,0≤f y)
    (j : x∈Icc a (a+h)) :
    avg h f x≤2*avg (2*h) f a := by
  have n := intervalIntegral.integral_mono_interval j.1 (show x≤x+h by linarith)
    (show x+h≤a+2*h by linarith only [j.2]) (Eventually.of_forall e)
    (i.intervalIntegrable _ _ (μ:=volume))
  unfold avg
  field_simp
  rw [mul_comm h 2]
  linarith only [n]

theorem weighted_young (i : 0≤x) (j : 0≤y) (r : s^2≤x*y) (a b : ℝ) :
    2*a*b*s≤a^2*x+b^2*y := by
  rcases i.eq_or_lt with k|k
  · rw [←k,zero_mul] at r
    have z : s=0 := by nlinarith
    rw [z,mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ k
  linarith only [sq_nonneg (a*x-b*s),mul_le_mul_of_nonneg_left r (sq_nonneg b)]

theorem avg_square (p : 0<h) (c : 0<C) (i : Continuous f) (j : Continuous g)
    (l : Continuous u) (k : ∀ t,0≤g t) (r : ∀ t,0≤u t)
    (m : ∀ t,f t^2≤g t*u t) (b : avg h g x≤C) :
    avg h f x^2≤C*avg h u x := by
  let a := avg h f x
  have n := avg_mon p (show Continuous (fun y => 2*a*C*f y) by fun_prop)
    (show Continuous (fun y => a^2*g y+C^2*u y) by fun_prop)
    (x:=x) (fun t _ => weighted_young (k t) (r t) (m t) a C)
  rw [avg_scale,avg_add (by fun_prop) (by fun_prop),avg_scale,avg_scale] at n
  apply le_of_mul_le_mul_left _ c
  unfold a at n
  linarith only [n,mul_le_mul_of_nonneg_left b (sq_nonneg (avg h f x))]

end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.avg_close
#print axioms LengthGrowth.LongChords.Recovery.avg_prime
#print axioms LengthGrowth.LongChords.Recovery.secant_avg
#print axioms LengthGrowth.LongChords.Recovery.total_avg
#print axioms LengthGrowth.LongChords.Recovery.avg_square
#print axioms LengthGrowth.LongChords.Recovery.local_mass

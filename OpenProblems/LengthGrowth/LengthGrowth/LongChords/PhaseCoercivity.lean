import LengthGrowth.ActualFlow.PhaseSplit
import LengthGrowth.ActualFlow.MovingAverage
import LengthGrowth.ActualFlow.GrowthEquivalence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.BoundedVariation
import Mathlib.Tactic.GCongr

/-! # Closure, angular dissipation and energy on a weak phase slice -/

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
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}

def AC2 (P : ℝ) (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 P ∧
  IntervalIntegrable (fun s => deriv f s^2) volume 0 P

theorem ac_pow (h : AbsolutelyContinuousOnInterval f 0 P) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun s => f s^n) 0 P := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | succ n ih => simp only [pow_succ];exact ih.fun_mul h

theorem AC2.cont (h : AC2 P f) : ContinuousOn f (uIcc 0 P) := h.1.continuousOn

theorem AC2.weighted (h : AC2 P f) (c : ContinuousOn g (uIcc 0 P)) :
    IntervalIntegrable (fun s => g s*deriv f s^2) volume 0 P := h.2.continuousOn_mul c

theorem ordered_osc (d : AbsolutelyContinuousOnInterval f 0 P)
    (i : x∈Icc 0 P) (j : y∈Icc 0 P) (h : x≤y) :
    |f y-f x|≤∫ s in 0..P, |deriv f s| := by
  have z : uIcc x y ⊆ uIcc 0 P := by
    rw [uIcc_of_le h,uIcc_of_le (i.1.trans i.2)]
    exact Icc_subset_Icc i.1 j.2
  rw [←(d.mono z).integral_deriv_eq_sub]
  have l : |∫ s in x..y,deriv f s|≤∫ s in x..y,|deriv f s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=deriv f) h
  exact l.trans (intervalIntegral.integral_mono_interval i.1 h j.2
    (Eventually.of_forall (fun s => abs_nonneg _)) d.intervalIntegrable_deriv.abs)

theorem osc_sq (p : 0<P) (d : AbsolutelyContinuousOnInterval f 0 P)
    (i : x∈Icc 0 P) (j : y∈Icc 0 P) (v : IntervalIntegrable g volume 0 P)
    (m : ∀ᵐ s, s∈uIcc 0 P → deriv f s^2≤g s) :
    (f x-f y)^2≤P*(∫ s in 0..P,g s) := by
  let b := ∫ s in 0..P, |deriv f s|
  have a : |f x-f y|≤b := by
    rcases le_total x y with k|k
    · rw [abs_sub_comm];exact ordered_osc d i j k
    exact ordered_osc d j i k
  have l : (∫ s in 0..P,(2*P*b)* |deriv f s|)≤∫ s in 0..P,P^2*g s+b^2 := by
    apply intervalIntegral.integral_mono_ae_restrict p.le
      (d.intervalIntegrable_deriv.abs.const_mul _) ((v.const_mul _).add intervalIntegrable_const)
    filter_upwards [ae_restrict_of_ae m,ae_restrict_mem measurableSet_Icc] with s hs w
    have e := hs (by rwa [uIcc_of_le p.le])
    change 2*P*b* |deriv f s|≤P^2*g s+b^2
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg P),sq_nonneg (P* |deriv f s|-b),
      show (P* |deriv f s|)^2=P^2*deriv f s^2 by rw [mul_pow,sq_abs]]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (v.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at l
  have v := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at v
  exact v.trans (le_of_mul_le_mul_left (by unfold b at *;linarith only [l]) p)

end Phase

end

/-! ## A closed spatial slice in the transported phase coordinate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}

/-- Write the speed as 1/u². The two real components of its unit direction are
x and y. Derivatives on this interval are understood almost everywhere. -/
structure Slice (P : ℝ) where
  period : 0<P
  u : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  au : AC2 P u
  ax : AC2 P x
  ay : AC2 P y
  positive : ∀ s,0<u s
  unit : ∀ s,x s^2+y s^2=1
  loopU : u P=u 0
  loopX : x P=x 0
  loopY : y P=y 0
  closeX : (∫ s in 0..P,x s/u s^2)=0
  closeY : (∫ s in 0..P,y s/u s^2)=0

namespace Slice
variable (z : Slice P)

def mass := ∫ s in 0..P,z.u s^2
def size := ∫ s in 0..P,1/z.u s^2
def angleD (s : ℝ) := deriv z.x s^2+deriv z.y s^2
def bendD (s : ℝ) := 8*z.u s^8*deriv z.u s^2+z.u s^10*z.angleD s
def growD (s : ℝ) := z.u s^6*z.angleD s
def diss := ∫ s in 0..P,z.bendD s
def expansion := ∫ s in 0..P,z.growD s

theorem mass_pos : 0<z.mass :=
  intervalIntegral.integral_pos z.period (z.au.cont.pow 2 |>.mono (by
    rw [uIcc_of_le z.period.le]))
    (fun _ _ => sq_nonneg _) ⟨0,⟨le_rfl,z.period.le⟩,sq_pos_of_pos (z.positive _)⟩

theorem angleD_nonneg (s : ℝ) : 0≤z.angleD s := by unfold angleD;positivity
theorem bendD_nonneg (s : ℝ) : 0≤z.bendD s := by
  have := z.angleD_nonneg s
  unfold bendD
  positivity

theorem angle_fin : IntervalIntegrable z.angleD volume 0 P := z.ax.2.add z.ay.2

theorem bend_fin : IntervalIntegrable z.bendD volume 0 P :=
  (z.au.weighted (continuousOn_const.mul (z.au.cont.pow 8))).add
    (z.angle_fin.continuousOn_mul (z.au.cont.pow 10))

theorem grow_fin : IntervalIntegrable z.growD volume 0 P :=
  z.angle_fin.continuousOn_mul (z.au.cont.pow 6)

theorem orthogonal (s : ℝ) (a : DifferentiableAt ℝ z.x s)
    (b : DifferentiableAt ℝ z.y s) :
    z.x s*deriv z.x s+z.y s*deriv z.y s=0 := by
  have d := (a.hasDerivAt.fun_pow 2).fun_add (b.hasDerivAt.fun_pow 2)
  rw [show (fun t => z.x t^2+z.y t^2)=(fun _ => (1:ℝ)) from funext z.unit] at d
  have e := d.unique (hasDerivAt_const _ _)
  norm_num at e
  linarith only [e]

def direction (s t : ℝ) := z.x s*z.x t+z.y s*z.y t

theorem direction_cont (s : ℝ) : ContinuousOn (z.direction s) (uIcc 0 P) :=
  (continuousOn_const.mul z.ax.cont).add (continuousOn_const.mul z.ay.cont)

theorem opposite (s : ℝ) : ∃ t∈Icc 0 P,z.direction s t≤0 := by
  have cx := z.ax.cont.div (z.au.cont.pow 2) (fun x _ => (sq_pos_of_pos (z.positive x)).ne')
  have cy := z.ay.cont.div (z.au.cont.pow 2) (fun x _ => (sq_pos_of_pos (z.positive x)).ne')
  have z0 : (∫ t in 0..P,z.direction s t/z.u t^2)=0 := by
    have a : ContinuousOn (fun t => z.x s*(z.x t/z.u t^2)) (uIcc 0 P) :=
      continuousOn_const.mul cx
    have b : ContinuousOn (fun t => z.y s*(z.y t/z.u t^2)) (uIcc 0 P) :=
      continuousOn_const.mul cy
    simp only [direction,add_div,mul_div_assoc]
    rw [intervalIntegral.integral_add a.intervalIntegrable b.intervalIntegrable,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,z.closeX,z.closeY]
    ring
  by_contra! w
  have e (t) (i : t∈Icc 0 P) := div_pos (w t i) (sq_pos_of_pos (z.positive t))
  have h := (z.direction_cont s).div (z.au.cont.pow 2)
    (fun x _ => (sq_pos_of_pos (z.positive x)).ne')
  have p : 0<∫ t in 0..P,z.direction s t/z.u t^2 :=
    intervalIntegral.integral_pos z.period (h.mono (by rw [uIcc_of_le z.period.le]))
      (fun t i => (e t (Ioc_subset_Icc_self i)).le) ⟨0,⟨le_rfl,z.period.le⟩,e 0 ⟨le_rfl,z.period.le⟩⟩
  exact p.ne' z0

end Slice

end Phase

end

/-! ## The projected inverse speed estimate with its sharp algebraic factor -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Slice
variable (z : Slice P)

theorem direction_square (s r t : ℝ) :
    (z.x s*r+z.y s*t)^2≤r^2+t^2 := by
  have e : (z.x s*r+z.y s*t)^2+(z.y s*r-z.x s*t)^2=r^2+t^2 := by
    linear_combination (r^2+t^2)*z.unit s
  linarith only [e,sq_nonneg (z.y s*r-z.x s*t)]

theorem direction_ac (s : ℝ) :
    AbsolutelyContinuousOnInterval (z.direction s) 0 P :=
  (z.ax.1.const_mul _).add (z.ay.1.const_mul _)

theorem direction_deriv (s : ℝ) (dx : DifferentiableAt ℝ z.x t)
    (dy : DifferentiableAt ℝ z.y t) :
    HasDerivAt (z.direction s) (z.x s*deriv z.x t+z.y s*deriv z.y t) t :=
  (dx.hasDerivAt.const_mul _).fun_add (dy.hasDerivAt.const_mul _)

theorem projection_sq (s : ℝ) (du : DifferentiableAt ℝ z.u t)
    (dx : DifferentiableAt ℝ z.x t) (dy : DifferentiableAt ℝ z.y t) :
    deriv (fun a => z.u a^5*z.direction s a) t^2≤25/8*z.bendD t := by
  have h := (du.hasDerivAt.fun_pow 5).fun_mul (z.direction_deriv s dx dy)
  rw [h.deriv]
  norm_num
  let U := 5*z.u t^4*deriv z.u t
  let V := z.u t^5
  have m := z.direction_square s (U*z.x t+V*deriv z.x t) (U*z.y t+V*deriv z.y t)
  have a : (U*z.x t+V*deriv z.x t)^2+(U*z.y t+V*deriv z.y t)^2=
      U^2+V^2*z.angleD t := by
    unfold angleD
    linear_combination U^2*z.unit t+2*U*V*z.orthogonal t dx dy
  rw [a] at m
  unfold U V at m
  unfold direction bendD
  linarith only [m,mul_nonneg (show 0≤z.u t^10 by positivity) (z.angleD_nonneg t)]

theorem at_point (s : ℝ) (i : s∈Icc 0 P) :
    z.u s^10≤25/8*P*z.diss := by
  obtain ⟨t,j,n⟩ := z.opposite s
  have c := (ac_pow z.au.1 5).fun_mul (z.direction_ac s)
  have h := osc_sq z.period c i j (z.bend_fin.const_mul (25/8)) (by
    filter_upwards [z.au.1.ae_differentiableAt,z.ax.1.ae_differentiableAt,
      z.ay.1.ae_differentiableAt] with a u x y k
    exact z.projection_sq s (u k) (x k) (y k))
  rw [intervalIntegral.integral_const_mul,show z.direction s s=1 by
    rw [direction,←sq,←sq,z.unit],mul_one] at h
  have a := z.positive s
  have b := z.positive t
  have e : z.u s^5≤z.u s^5-z.u t^5*z.direction s t :=
    by linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤z.u t^5 by positivity) n]
  unfold diss
  linarith only [h,pow_le_pow_left₀ (by positivity) e 2]

theorem coercive : 8*z.mass^5≤25*P^6*z.diss := by
  obtain ⟨s,hs,h⟩ := isCompact_uIcc.exists_isMaxOn (show (uIcc 0 P).Nonempty from ⟨0,left_mem_uIcc⟩)
    (z.au.cont.pow 2)
  have b : z.mass≤P*z.u s^2 := by
    have e := intervalIntegral.integral_mono_on z.period.le
      ((z.au.cont.pow 2).intervalIntegrable (μ:=volume)) (intervalIntegrable_const (c:=z.u s^2))
      (fun t i => h (by rwa [uIcc_of_le z.period.le]))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
    exact e
  have j := z.period
  have w := z.at_point s (by rwa [←uIcc_of_le z.period.le])
  linarith only [pow_le_pow_left₀ z.mass_pos.le b 5,mul_le_mul_of_nonneg_left w (show 0≤P^5 by positivity)]

end Slice
end Phase

end

/-! ## Closure forces strictly positive angular dissipation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Slice
variable (z : Slice P)

theorem turns : 0<∫ s in 0..P,z.angleD s := by
  obtain ⟨s,j,n⟩ := z.opposite 0
  have h := osc_sq z.period (z.direction_ac 0) (left_mem_Icc.mpr z.period.le) j z.angle_fin (by
    filter_upwards [z.ax.1.ae_differentiableAt,z.ay.1.ae_differentiableAt] with t x y i
    rw [(z.direction_deriv 0 (x i) (y i)).deriv]
    exact z.direction_square _ _ _)
  rw [show z.direction 0 0=1 by rw [direction,←sq,←sq,z.unit]] at h
  by_contra! m
  exact (sq_pos_of_pos (show 0<1-z.direction 0 s by linarith)).not_ge
    (h.trans (mul_nonpos_of_nonneg_of_nonpos z.period.le m))

theorem expansion_pos : 0<z.expansion := by
  obtain ⟨s,_,a⟩ := isCompact_uIcc.exists_isMinOn
    (show (uIcc 0 P).Nonempty from ⟨0,left_mem_uIcc⟩) z.au.cont
  have m := intervalIntegral.integral_mono_on z.period.le
    (z.angle_fin.const_mul (z.u s^6)) z.grow_fin (fun t i =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (z.positive s).le
        (show z.u s≤z.u t from a (by rwa [uIcc_of_le z.period.le])) 6) (z.angleD_nonneg t))
  rw [intervalIntegral.integral_const_mul] at m
  exact lt_of_lt_of_le (mul_pos (pow_pos (z.positive s) 6) z.turns) m

def velocity (b : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  (-3*b)*(2*z.u s^5*deriv z.u s*f s+z.u s^6*deriv f s)

theorem velo_formula {f : ℝ → ℝ} (d : DifferentiableAt ℝ f s)
    (du : DifferentiableAt ℝ z.u s) (b : ℝ) :
    z.velocity b f s= -3*b*z.u s^4*deriv (fun t => z.u t^2*f t) s := by
  rw [velocity,((du.hasDerivAt.fun_pow 2).fun_mul d.hasDerivAt).deriv]
  norm_num
  ring

theorem mass_power (du : DifferentiableAt ℝ z.u s) (x : DifferentiableAt ℝ z.x s)
    (y : DifferentiableAt ℝ z.y s) (b : ℝ) :
    deriv (fun t => z.u t^4*z.x t) s*z.velocity b z.x s+
      deriv (fun t => z.u t^4*z.y t) s*z.velocity b z.y s= -3*b*z.bendD s := by
  rw [((du.hasDerivAt.fun_pow 4).fun_mul x.hasDerivAt).deriv,
    ((du.hasDerivAt.fun_pow 4).fun_mul y.hasDerivAt).deriv]
  unfold velocity bendD angleD
  norm_num
  linear_combination -24*b*z.u s^8*deriv z.u s^2*z.unit s-
    18*b*z.u s^9*deriv z.u s*z.orthogonal s x y

theorem size_power (x : DifferentiableAt ℝ z.x s) (y : DifferentiableAt ℝ z.y s) (b : ℝ) :
    -(deriv z.x s*z.velocity b z.x s+deriv z.y s*z.velocity b z.y s)=3*b*z.growD s := by
  unfold velocity growD angleD
  linear_combination 6*b*z.u s^5*deriv z.u s*z.orthogonal s x y

end Slice
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.osc_sq
#print axioms LengthGrowth.LongChords.Phase.Slice.orthogonal
#print axioms LengthGrowth.LongChords.Phase.Slice.opposite
#print axioms LengthGrowth.LongChords.Phase.Slice.at_point
#print axioms LengthGrowth.LongChords.Phase.Slice.coercive
#print axioms LengthGrowth.LongChords.Phase.Slice.expansion_pos
#print axioms LengthGrowth.LongChords.Phase.Slice.mass_power
#print axioms LengthGrowth.LongChords.Phase.Slice.size_power

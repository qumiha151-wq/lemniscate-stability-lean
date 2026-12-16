import LemniscateSpectrum.Cyclic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Primitives of L² data and a forced trace equation. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Periodic
variable {L : ℝ}

abbrev measure (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)
abbrev Space (L : ℝ) := Lp ℂ 2 (measure L)

def window (L t : ℝ) : Space L :=
  indicatorConstLp 2 measurableSet_Ioc (measure_ne_top _ (Ioc (0:ℝ) t)) (1:ℂ)

/-- The lower endpoint is fixed and values beyond the interval are clamped. -/
def primitive (H : Space L) (t : ℝ) : ℂ := inner ℂ (window L t) H

theorem primitive_eq (H : Space L) (t : ℝ) :
    primitive H t = ∫ x in Ioc (0:ℝ) t, H x ∂measure L := by
  rw [primitive,window,L2.inner_indicatorConstLp_eq_inner_setIntegral]
  simp

theorem primitive_zero (H : Space L) : primitive H 0 = 0 := by simp [primitive_eq]

theorem primitive_add (H K : Space L) :
    primitive (H+K) = fun t => primitive H t + primitive K t := by
  funext t;exact inner_add_right _ _ _

theorem primitive_smul (H : Space L) (a : ℂ) :
    primitive (a • H) = fun t => a * primitive H t := by
  funext t;exact inner_smul_right _ _ _

theorem zero_primitive : primitive (0:Space L) = 0 := by
  funext t; simp [primitive]

theorem primitive_cont (H : Space L) : Continuous (primitive H) := by
  have h := (Lp.memLp H).integrable (by norm_num)
  have e : primitive H =
      fun t => ∫ x in (0:ℝ)..max 0 t, H x ∂measure L := by
    funext t
    rw [primitive_eq,intervalIntegral.integral_of_le (le_max_left _ _)]
    rcases le_total 0 t with a|a
    · rw [max_eq_right a]
    · simp only [max_eq_left a,Ioc_eq_empty_of_le a,Ioc_self]
  rw [e]
  exact (intervalIntegral.continuous_primitive
    (fun _ _ => h.intervalIntegrable) 0).comp (continuous_const.max continuous_id)

def envelope (L : ℝ) : ℝ := (measureUnivNNReal (measure L) : ℝ) ^ (2:ENNReal).toReal⁻¹

theorem window_bound (L t : ℝ) : ‖window L t‖ ≤ envelope L := by
  rw [← mul_one (envelope L)]
  apply Lp.norm_le_of_ae_bound (by norm_num : (0:ℝ) ≤ 1)
  unfold window
  filter_upwards [indicatorConstLp_coeFn (μ:=measure L) (s:=Ioc (0:ℝ) t)
    (hs:=measurableSet_Ioc) (p:=2) (hμs:=measure_ne_top _ _) (c:=(1:ℂ))] with x h
  rw [h]
  by_cases a : x ∈ Ioc (0:ℝ) t <;> simp [a]

theorem joint (L : ℝ) : Continuous (Function.uncurry (primitive (L:=L))) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨H,t⟩
  have g : Tendsto (fun p : Space L × ℝ => envelope L * ‖p.1-H‖) (𝓝 (H,t)) (𝓝 0) := by
    have c : Continuous (fun p : Space L × ℝ => envelope L * ‖p.1-H‖) := by fun_prop
    simpa only [sub_self,norm_zero,mul_zero] using c.tendsto (H,t)
  have v : Tendsto (fun p : Space L × ℝ => primitive (p.1-H) p.2) (𝓝 (H,t)) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun p => by
      rw [sub_zero,primitive]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (window_bound L p.2) (norm_nonneg _))) g
  have a := v.add (((primitive_cont H).comp continuous_snd).tendsto (H,t))
  rw [zero_add] at a
  apply a.congr'
  exact Eventually.of_forall fun p => by simp [Function.uncurry,primitive,inner_sub_right]

end Periodic

end

section

open Periodic

namespace Cell
variable {P L : ℝ} (C : Cell P)

abbrev Trace := ℝ → Data

/-- In one dimension these are the H⁴ traces of (A-w)f=H.
After adding one quarter of the primitive of H to f''', all four
coordinates are continuously differentiable on the closed interval. -/
structure Interior (w : ℂ) (H : Space L) (U : Trace) : Prop where
  cont : ContinuousOn U (Icc 0 L)
  ode : ∀ t ∈ Icc 0 L, HasDerivWithinAt
    (fun x => U x - force (primitive H x)) (C.system w t (U t)) (Icc 0 L) t

structure Weak (w : ℂ) (H : Space L) (U : Trace) : Prop extends C.Interior w H U where
  seam : U L = U 0

theorem forcing_add (x y : ℂ) : force (x+y) = force x + force y := by
  simp only [force,Prod.mk_add_mk,zero_add]
  rw [neg_add,add_div]

theorem forcing_smul (b x : ℂ) : force (b*x) = b • force x := by
  simp only [force,Prod.smul_mk,smul_eq_mul,mul_zero]
  rw [←mul_div_assoc,mul_neg]

theorem forcing_zero : force 0 = 0 := by simp only [force,neg_zero,zero_div];rfl

theorem system_smul (w : ℂ) (t : ℝ) (b : ℂ) (x : Data) :
    C.system w t (b • x) = b • (C.system w t x) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change C.tail w t (b • x) = b * C.tail w t x
  simp only [tail,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {C} {w : ℂ} {H K : Space L} {U V : Trace}

theorem Interior.add (p : C.Interior w H U) (q : C.Interior w K V) :
    C.Interior w (H+K) (U+V) := by
  refine ⟨p.cont.add q.cont,fun t ht => ?_⟩
  have f : (fun x => (U+V) x - force (primitive (H+K) x)) =
      (fun x => U x - force (primitive H x)) + (fun x => V x - force (primitive K x)) := by
    funext x
    simp only [primitive_add,Pi.add_apply,forcing_add]
    abel
  rw [f,Pi.add_apply,map_add]
  exact (p.ode t ht).add (q.ode t ht)

theorem Interior.smul (p : C.Interior w H U) (b : ℂ) :
    C.Interior w (b • H) (b • U) := by
  refine ⟨continuousOn_const.smul p.cont,fun t ht => ?_⟩
  have f : (fun x => (b • U) x - force (primitive (b • H) x)) =
      b • (fun x => U x - force (primitive H x)) := by
    funext x
    simp only [primitive_smul,Pi.smul_apply,forcing_smul,smul_sub]
  rw [f,Pi.smul_apply,C.system_smul]
  exact (p.ode t ht).const_smul b

theorem Weak.add (p : C.Weak w H U) (q : C.Weak w K V) : C.Weak w (H+K) (U+V) :=
  ⟨p.toInterior.add q.toInterior,by simp only [Pi.add_apply,p.seam,q.seam]⟩

theorem Weak.smul (p : C.Weak w H U) (b : ℂ) : C.Weak w (b • H) (b • U) :=
  ⟨p.toInterior.smul b,by simp only [Pi.smul_apply,p.seam]⟩

theorem Interior.equality (p : C.Interior w H U) (q : C.Interior w H V)
    (e : U 0 = V 0) : EqOn U V (Icc 0 L) := by
  have k := p.add (q.smul (-1))
  simp only [neg_one_smul,add_neg_cancel] at k
  have v := k.ode
  simp only [zero_primitive,Pi.zero_apply,forcing_zero,sub_zero] at v
  have z (t : ℝ) (_ : t ∈ Icc 0 L) : HasDerivWithinAt (fun _ => (0:Data))
      (C.system w t 0) (Icc 0 L) t := by
    rw [map_zero];exact (hasDerivAt_const _ _).hasDerivWithinAt
  have d := LinearODE.unique_within (C.sys_time w) v z (by simp [e])
  intro x hx
  exact sub_eq_zero.mp (d hx)

end Cell

end

section

open Periodic
namespace Cell
variable {P L : ℝ} {C : Cell P} {w : ℂ} {X : Jet} {U : Trace} {n : ℕ}

theorem Full.interior (s : C.Full w X) : C.Interior w (0:Space L) X.data := by
  refine ⟨(continuous_iff_continuousAt.mpr fun t => (s.evolves t).continuousAt).continuousOn,?_⟩
  simp only [zero_primitive,Pi.zero_apply,forcing_zero,sub_zero]
  exact fun t _ => (s.evolves t).hasDerivWithinAt

theorem Full.return_map (s : C.Full w X) (e : X.data (n*P) = X.data 0) :
    Function.Periodic X.f (n*P) := by
  have b : C.Full w (X.shift (n*P)) := by
    refine ⟨s.smooth.shift _,fun t => ?_⟩
    rw [C.op_shift,s.eqn]; rfl
  have a : (X.shift (n*P)).data 0 = X.data 0 := by
    change X.data (0+n*P) = _
    rw [zero_add,e]
  exact fun t => congrArg Prod.fst (b.unique s a t)

theorem Full.traces (s : C.Full w X) (p : Function.Periodic X.f L) :
    C.Weak w (0:Space L) X.data := by
  have h : Jet.Twist L 1 X.f := fun t => by rw [one_mul,p t]
  obtain ⟨a,b⟩ := h.seam s.smooth norm_one
  have t : X.h L = X.h 0 := by simpa only [Jet.jump,map_one,one_mul,sub_eq_zero] using b
  exact ⟨s.interior,by simp only [Jet.data,a.m0,a.m1,t,a.m3,one_mul]⟩

theorem Weak.homogeneous {U : Trace} (p : C.Weak w (0:Space (n*P)) U) :
    ∃ X, C.Full w X ∧ Function.Periodic X.f (n*P) ∧ EqOn U X.data (Icc 0 (n*P)) := by
  have b := C.extend w (U 0)
  have e := p.toInterior.equality b.interior (C.ivp_zero w _ continuous_zero).symm
  have h : 0 ≤ n*P := mul_nonneg (Nat.cast_nonneg _) C.pos.le
  exact ⟨_,b,b.return_map (by rw [←e (right_mem_Icc.mpr h),←e (left_mem_Icc.mpr h),p.seam]),e⟩

theorem Weak.unique {H : Space (n*P)} {V : Trace} (p : C.Weak w H U) (q : C.Weak w H V)
    (r : ¬ C.PeriodicMode n w) : EqOn U V (Icc 0 (n*P)) := by
  have k := p.add (q.smul (-1))
  simp only [neg_one_smul,add_neg_cancel] at k
  obtain ⟨Y,b,t,g⟩ := k.homogeneous
  have nu : ¬ Y.Nonzero P := fun ⟨x,_,a⟩ => r ⟨Y,b,t,x,a⟩
  obtain ⟨a,c,d,f,_⟩ := b.smooth.zero C.pos nu 0 (left_mem_Icc.mpr C.pos.le)
  have z : Y.data 0 = 0 := by simp only [Jet.data,a,c,d,f];rfl
  exact fun x hx => sub_eq_zero.mp ((g hx).trans (b.zero z x))

end Cell

end

section

open Periodic

namespace Cell
variable {P L : ℝ} (C : Cell P) (w : ℂ)

/-- Equation for the corrected trace V = U - force (primitive H).
Its derivative has a continuous right hand side even when H is only L². -/
def affine (H : Space L) (t : ℝ) : (Data × ℝ) →L[ℝ] (Data × ℝ) :=
  ((C.system w t).comp (ContinuousLinearMap.fst ℝ Data ℝ +
    (ContinuousLinearMap.snd ℝ Data ℝ).smulRight (force (primitive H t)))).prod 0

theorem affine_apply (H : Space L) (t : ℝ) (v : Data × ℝ) :
    C.affine w H t v = (C.system w t (v.1 + v.2 • force (primitive H t)),(0:ℝ)) := rfl

theorem affine_cont :
    Continuous (Function.uncurry (C.affine (L:=L) w)) := by
  rw [continuous_clm_apply]
  intro v
  have a := (C.sys_time w).comp (continuous_snd (X:=Space L))
  have b := (continuous_const (y:=v.2)).smul (force_cont.comp (Periodic.joint L))
  exact (a.clm_apply ((continuous_const (y:=v.1)).add b)).prodMk (continuous_const (y:=(0:ℝ)))

theorem affine_fixed (H : Space L) : Continuous (C.affine w H) :=
  (C.affine_cont (L:=L) w).comp (f:=fun t => (H,t)) (continuous_const.prodMk continuous_id)

def particular (H : Space L) (t : ℝ) : Data :=
  (LinearODE.solution (C.affine w H) (0,1) t).1 + force (primitive H t)

theorem particular_cont :
    Continuous (Function.uncurry (C.particular (L:=L) w)) := by
  have b := LinearODE.continuous_family (C.affine_cont (L:=L) w)
    (continuous_const (y:=((0:Data),(1:ℝ))))
  exact b.fst.add (force_cont.comp (Periodic.joint L))

theorem particular_zero (H : Space L) : C.particular w H 0 = 0 := by
  rw [particular,LinearODE.initial _ (C.affine_fixed w H),primitive_zero,forcing_zero,add_zero]

theorem particular_ok (H : Space L) : C.Interior w H (C.particular w H) := by
  have c : Continuous (C.particular w H) :=
    (C.particular_cont (L:=L) w).comp (f:=fun t => (H,t)) (continuous_const.prodMk continuous_id)
  let X := LinearODE.solution (C.affine w H) (0,1)
  have d (t : ℝ) : HasDerivAt X
      (C.system w t ((X t).1 + (X t).2 • force (primitive H t)),(0:ℝ)) t :=
    LinearODE.evolves _ (C.affine_fixed w H) t
  have e (s) : HasDerivAt (fun t => (X t).2) (0:ℝ) s := Jet.deriv2 (d s)
  refine ⟨c.continuousOn, fun t _ => ?_⟩
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => e x) (intervalIntegrable_const (a:=0) (b:=t) (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at u
  have k : (X t).2 = 1 :=
    (sub_eq_zero.mp u.symm).trans (congrArg Prod.snd
      (LinearODE.initial ((0:Data),(1:ℝ)) (C.affine_fixed w H)))
  have j : HasDerivAt (fun x => (X x).1)
      (C.system w t ((X t).1 + (X t).2 • force (primitive H t))) t := Jet.deriv1 (d t)
  rw [k,one_smul] at j
  simp only [particular,add_sub_cancel_right]
  exact j.hasDerivWithinAt

end Cell

end

section

namespace Cell
variable {P : ℝ} (C : Cell P) (w : ℂ) (L : ℝ)

def difference (v : Data) := (C.ivp w 0 v).data L - v

theorem difference_lin (a b : ℂ) (u v : Data) : C.difference w L (a • u + b • v) =
    a • C.difference w L u + b • C.difference w L v := by
  have e := (C.extend w (a • u + b • v)).unique ((C.extend w u).lin (C.extend w v) a b)
    (by rw [Jet.data_lin,C.ivp_zero _ _ continuous_zero,C.ivp_zero _ _ continuous_zero,
      C.ivp_zero _ _ continuous_zero]) L
  rw [difference,e,Jet.data_lin,difference,difference,smul_sub,smul_sub]
  abel

def terminal : Data →L[ℝ] Data :=
  LinearMap.toContinuousLinearMap
    ({ toFun := C.difference w L
       map_add' := by
         intro x y
         simpa only [one_smul] using C.difference_lin w L 1 1 x y
       map_smul' := by
         intro a x
         simpa only [real_scale,zero_smul,add_zero,RingHom.id_apply] using
           C.difference_lin w L a 0 x x } : Data →ₗ[ℝ] Data)

theorem terminal_apply (v : Data) :
    C.terminal w L v = (C.ivp w 0 v).data L - v := rfl

variable {w} {n : ℕ}

theorem terminal_kernel (r : ¬ C.PeriodicMode n w) {v : Data}
    (e : C.terminal w (n*P) v = 0) : v = 0 := by
  have b := C.extend w v
  rw [terminal_apply] at e
  have p := b.return_map (n:=n) ((sub_eq_zero.mp e).trans (C.ivp_zero w v continuous_zero).symm)
  have u : ¬(C.ivp w 0 v).Nonzero P := fun ⟨t,_,h⟩ => r ⟨_,b,p,t,h⟩
  obtain ⟨a,c,d,f,_⟩ := b.smooth.zero C.pos u 0 (left_mem_Icc.mpr C.pos.le)
  rw [←C.ivp_zero w v continuous_zero]
  simp only [Jet.data,a,c,d,f];rfl

theorem terminal_unit (r : ¬ C.PeriodicMode n w) : IsUnit (C.terminal w (n*P)) := by
  have inj : Function.Injective (C.terminal w (n*P)) :=
    fun x y e => sub_eq_zero.mp (C.terminal_kernel r (by rw [map_sub,e,sub_self]))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨inj,
    (LinearMap.injective_iff_surjective (f:=(C.terminal w (n*P)).toLinearMap)).mp inj⟩

theorem terminal_reach (r : ¬ C.PeriodicMode n w) (v : Data) :
    C.terminal w (n*P) (Ring.inverse (C.terminal w (n*P)) v) = v := by
  rw [← mul_apply_eq_comp,Ring.mul_inverse_cancel _ (C.terminal_unit r),one_apply_eq_self]
end Cell

end

end LemniscateSpectrum

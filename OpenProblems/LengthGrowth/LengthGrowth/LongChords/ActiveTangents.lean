import LengthGrowth.LongChords.StoppedTransport

/-! # Recover the continuous tangent across the periodic seam -/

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
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

theorem same_loop (p : Periodic f) (q : Periodic g) (v : EqOn f g (Icc 0 1)) : f=g := by
  funext x
  have r (l : ℝ → ℝ) (c : Periodic l) : l (Int.fract x)=l x := by
    simpa only [Int.fract,zsmul_eq_mul,mul_one] using c.sub_zsmul_eq (x:=x) ⌊x⌋
  exact (r f p).symm.trans ((v (rem_mem x)).trans (r g q))

theorem full_int (p : Periodic f) (e : IntervalIntegrable f volume 0 1) : LocInt f :=
  Function.Periodic.intervalIntegrable₀ p one_ne_zero e

theorem periodic_primitive (i : Periodic f) (p : Periodic g) (j : LocInt g)
    (h : ∀ x∈Icc (0:ℝ) 1,prim g x=f x-f 0) : ∀ x,prim g x=f x-f 0 := by
  have y : total g=0 := (h 1 (right_mem_Icc.mpr zero_le_one)).trans (sub_eq_zero.mpr (bdry i))
  have b : Periodic (prim g) := fun x => by rw [j.jump p,y,add_zero]
  have a : Periodic (fun x => f x-f 0) := fun x => by simp only [i x]
  exact congrFun (same_loop b a (fun {x} => h x))

def repeatValue (f : ℝ → ℝ) (x : ℝ) := f (Int.fract x)

theorem repeat_on (e : f 0=f 1) : EqOn (repeatValue f) f (Icc 0 1) := by
  intro x i
  rcases i.2.eq_or_lt with y|y
  · rw [repeatValue,y,Int.fract_one,e]
  rw [repeatValue,Int.fract_eq_self.mpr ⟨i.1,y⟩]

theorem repeat_loop (f) : Periodic (repeatValue f) := fun x => by simp only [repeatValue,Int.fract_add_one]

theorem interior_ae : ∀ᵐ x ∂clockVol,x∈Ioo (0:ℝ) 1 := by
  rw [show clockVol=volume.restrict (Ioo (0:ℝ) 1) from
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem base_step (i : AbsolutelyContinuousOnInterval X 0 1)
    (e : deriv X=ᵐ[clockVol] g) {x} (k : x∈Icc (0:ℝ) 1) :
    prim g x=X x-X 0 := by
  have a : uIcc 0 x ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le k.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right k.2
  rw [←(i.mono a).integral_deriv_eq_sub,prim,intervalIntegral.integral_of_le k.1,
    intervalIntegral.integral_of_le k.1]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right k.2) le_rfl) e.symm)

end Balance
end Material
end Recovery

end

/-! ## The continuous slope at the periodic seam -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

theorem identify_slope (u : LipschitzWith C.toNNReal X) (v : Periodic X)
    (a : Continuous f) (e : f 0=f 1) (j : deriv X=ᵐ[clockVol] f) :
    Continuous (deriv X) ∧ EqOn (deriv X) f (Icc 0 1) ∧ ∀ x,DifferentiableAt ℝ X x := by
  let g := repeatValue f
  have c : Continuous g := a.continuousOn.comp_fract'' e
  have q : deriv X=ᵐ[clockVol] g := j.trans (on_clock.mono (fun _ i => (repeat_on e i).symm))
  have r := periodic_primitive v (repeat_loop f) (fun a b => c.intervalIntegrable a b)
    (fun _ i => base_step (LocAC.lip u _ _) q i)
  have h (x) : HasDerivAt X (g x) x := by
    have l : (fun y => prim g y+X 0)=X := funext fun t => by rw [r,sub_add_cancel]
    exact l ▸ (prime c x).add_const (X 0)
  rw [show deriv X=g from funext fun x => (h x).deriv]
  exact ⟨c,repeat_on e,fun x => (h x).differentiableAt⟩

theorem periodic_ftc (p : Periodic f) (a : AbsolutelyContinuousOnInterval f 0 1) (x y) :
    (∫ t in x..y,deriv f t)=f y-f x := by
  have j := full_int (deriv_loop p) a.intervalIntegrable_deriv
  have r := periodic_primitive p (deriv_loop p) j (fun _ i => base_step a EventuallyEq.rfl i)
  rw [←j.move,r,r,sub_sub_sub_cancel_right]

end Balance
end Material
end Recovery

end

/-! ## Recovering tangents and endpoint values from actual stress -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

def tangent (m : ℝ) (R₀ W₁ : ℝ → ℝ) (x) := m*W₁ x/R₀ x^4

theorem stress_norm (r : R₀=magnitude W₁ W₂) (x) :
    R₀ x^4=W₁ x^2+W₂ x^2 := by
  rw [r,magnitude,show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem invert (a b m r : ℝ) (p : 0<r)
    (u : r^4=(m*invX a b)^2+(m*invY a b)^2) :
    a=m*(m*invX a b)/r^4 ∧ b=m*(m*invY a b)/r^4 := by
  have z : N a b≠0 := by
    intro h
    simp only [invX,invY,h,div_zero,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at u
    exact (pow_pos p 4).ne' u
  have e : r^4=m^2/N a b := by
    rw [u,mul_pow,mul_pow,←mul_add,←show N (invX a b) (invY a b)=(invX a b)^2+(invY a b)^2 from rfl,
      inv_radius (lt_of_le_of_ne (Planar.pos a b) (Ne.symm z)),mul_one_div]
  constructor
  · rw [eq_div_iff (pow_pos p 4).ne',e,invX]
    ring
  rw [eq_div_iff (pow_pos p 4).ne',e,invY]
  ring

theorem stress_tangent (i : 0<limitRoot m₁ Y₁ Y₂ t x) (k : x∈Icc 0 1) :
    grad Y₁ t x=tangent (m₁ t) (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) x ∧
    grad Y₂ t x=tangent (m₁ t) (limitRoot m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) x := by
  have r : limitRoot m₁ Y₁ Y₂ t x^4=
      limit1 m₁ Y₁ Y₂ t x^2+limit2 m₁ Y₁ Y₂ t x^2 := stress_norm rfl x
  unfold tangent
  simp only [limit1,limit2,clipped,trim_eq k,recoveredX,recoveredY] at r ⊢
  exact invert _ _ _ _ i r

theorem tangent_ct (a : Continuous R₀) (p : ∀ x,0<R₀ x) (i : Continuous W₁) (m) :
    Continuous (tangent m R₀ W₁) :=
  (continuous_const.mul i).div (a.pow 4) (fun x => (pow_pos (p x) _).ne')

theorem stress_seam (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : t∈Icc 0 1) (h : t∈active ps) :
    limit1 m₁ Y₁ Y₂ t 0=limit1 m₁ Y₁ Y₂ t 1 ∧
    limit2 m₁ Y₁ Y₂ t 0=limit2 m₁ Y₁ Y₂ t 1 ∧
    limitRoot m₁ Y₁ Y₂ t 0=limitRoot m₁ Y₁ Y₂ t 1 := by
  obtain ⟨j,v,D,p⟩ := active_pick i h
  have a := (v₁.subsequence v).paired (r₁:=fun _ => t) (D:=D) i
    (fun _ => i) tendsto_const_nhds p
  have e {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (u : Slow F f) (l : ∀ n,Periodic (F n)) : f 0=f 1 :=
    tendsto_nhds_unique ((u.uniform.tendsto_at (left_mem_Icc.mpr zero_le_one)).congr'
      (Eventually.of_forall fun n => (bdry (l n)).symm))
        (u.uniform.tendsto_at (right_mem_Icc.mpr zero_le_one))
  have f := e a.one (fun n => Axis.raw_period _)
  have g := e a.two (fun n => Axis.raw_period _)
  refine ⟨f,g,?_⟩
  simp only [limitRoot,magnitude,f,g]

end Balance
end Material
end Recovery

end

/-! ## Positive-speed slices of the actual limiting profile -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

structure Moving (C K m α : ℝ) (R₀ W₁ W₂ X V : ℝ → ℝ) (L₁ : Field → ℝ) : Prop where
  space : Slice C X V
  band : Band K m R₀
  local_loss : Sharp m α R₀ W₁ W₂ L₁
  dx : EqOn (deriv X) (tangent m R₀ W₁) (Icc 0 1)
  dy : EqOn (deriv V) (tangent m R₀ W₂) (Icc 0 1)
  cx : Continuous (deriv X)
  cy : Continuous (deriv V)
  first : ∀ x,DifferentiableAt ℝ X x
  second : ∀ x,DifferentiableAt ℝ V x

theorem from_active (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : t∈Icc 0 1) (h : t∈active ps)
    (p : Sharp (m₁ t) α (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) L₁) :
    Moving C (bound c M) (m₁ t) α (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t)
      (limit2 m₁ Y₁ Y₂ t) (lift Y₁ t) (lift Y₂ t) L₁ := by
  obtain ⟨e,g,y⟩ := stress_seam v₁ i h
  have a := p.data
  have r₁ := tangent_ct a.root a.pos a.one (m₁ t)
  have r₂ := tangent_ct a.root a.pos a.two (m₁ t)
  have z : ∀ x∈Icc (0:ℝ) 1,grad Y₁ t x=tangent (m₁ t) (limitRoot m₁ Y₁ Y₂ t)
        (limit1 m₁ Y₁ Y₂ t) x ∧ grad Y₂ t x=tangent (m₁ t) (limitRoot m₁ Y₁ Y₂ t)
        (limit2 m₁ Y₁ Y₂ t) x := fun x j => stress_tangent (a.pos x) j
  obtain ⟨j₁,k₁,l₁⟩ := identify_slope (lip v₁.one t) (period _ _) r₁ (by simp only [tangent,e,y])
    ((slope_eq v₁.one i).trans (on_clock.mono fun x b => (z x b).1))
  obtain ⟨j₂,k₂,l₂⟩ := identify_slope (lip v₁.two t) (period _ _) r₂ (by simp only [tangent,g,y])
    ((slope_eq v₁.two i).trans (on_clock.mono fun x b => (z x b).2))
  exact ⟨⟨c_nonneg v₁.one,lip v₁.one t,lip v₁.two t,period _ _,period _ _⟩,
    limiting_band v₁ i h,p,k₁,k₂,j₁,j₂,l₁,l₂⟩

end Balance
end Material
end Recovery

end

/-! ## Absolute continuity of the inverted tangent -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

theorem base_congr (h : AbsolutelyContinuousOnInterval f 0 1) (i : EqOn f g (Icc 0 1)) :
    AbsolutelyContinuousOnInterval g 0 1 := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε r
  obtain ⟨δ,d,l⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp h ε r
  refine ⟨δ,d,fun E a t => ?_⟩
  apply lt_of_eq_of_lt _ (l E a t)
  apply Finset.sum_congr rfl
  intro k v
  obtain ⟨p,q⟩ := a.1 k v
  rw [uIcc_of_le zero_le_one] at p q
  rw [i p,i q]

theorem inverse_base (h : AbsolutelyContinuousOnInterval f 0 1)
    (p : 0<ε) (u : ∀ x,ε≤f x) :
    AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) 0 1 := by
  apply Phase.Time.ac_of_control (h.const_mul (ε^2)⁻¹)
  intro x y
  have a := p.trans_le (u x)
  have b := p.trans_le (u y)
  rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos (by positivity : 0<(ε^2)⁻¹)]
  have e : (f x)⁻¹-(f y)⁻¹=(f y-f x)/(f x*f y) := by field_simp
  rw [e,abs_div,abs_of_pos (mul_pos a b),abs_sub_comm,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by rw [pow_two];exact mul_le_mul (u x) (u y) p.le a.le)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem tangent_ac (a : Phase.AC2 1 W₁) (b : Phase.AC2 1 W₂)
    (q : Band K m R₀) (r : R₀=magnitude W₁ W₂) (g : ℝ → ℝ) (e : Phase.AC2 1 g) :
    AbsolutelyContinuousOnInterval (tangent m R₀ g) 0 1 := by
  have l : AbsolutelyContinuousOnInterval (fun x => R₀ x^4) 0 1 := by
    simp only [stress_norm r,pow_two]
    exact (a.1.mul a.1).add (b.1.mul b.1)
  have p := q.pos
  have z := inverse_base (ε:=(1/K)^2) l (by positivity) (fun x => by
    rw [show 4=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (q.range x).1 2)
  unfold tangent
  simp only [div_eq_mul_inv]
  exact (e.1.const_mul m).mul z

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.same_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.full_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.periodic_primitive
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.repeat_on
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.repeat_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.interior_ae
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.base_step
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.identify_slope
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.periodic_ftc
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stress_norm
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.invert
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stress_tangent
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tangent_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stress_seam
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.from_active
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.base_congr
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.inverse_base
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tangent_ac

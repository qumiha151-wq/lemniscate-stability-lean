import LengthGrowth.LongChords.PhaseChannels

/-! # Factorization through possibly flat phase coordinates -/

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

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

structure Gauge (P D : ℝ) (A₀ n₀ : ℝ → ℝ) : Prop where
  period : 0<P
  length : total n₀=P
  loc : LocInt n₀
  loop : Periodic n₀
  range : ∀ x,n₀ x∈Icc 0 D
  value : ∃ a,A₀=positionOf n₀ a

theorem scale_gauge (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : t∈inside T τ) :
    Gauge P (densityBound M C) (potential m₁ τ ν Y₁ Y₂ t) (densityAt m₁ Y₁ Y₂ t) :=
  ⟨v₁.positive,density_total v₁ d i,density_loc v₁ d t,density_loop _ _ _ _,
    density_bound v₁ d i.1,_,rfl⟩

theorem Gauge.cont (w : Gauge P D A₀ n₀) : Continuous A₀ := by
  obtain ⟨_,rfl⟩ := w.value
  exact position_ct w.loc _

theorem Gauge.ac (w : Gauge P D A₀ n₀) : AbsolutelyContinuousOnInterval A₀ 0 1 := by
  obtain ⟨_,rfl⟩ := w.value
  exact position_ac w.loc _

theorem Gauge.ae (w : Gauge P D A₀ n₀) : deriv A₀=ᵐ[clockVol] n₀ := by
  obtain ⟨_,rfl⟩ := w.value
  exact position_deriv w.loc _

theorem Gauge.diff (w : Gauge P D A₀ n₀) (x y) : A₀ y-A₀ x=∫ z in x..y,n₀ z := by
  obtain ⟨_,rfl⟩ := w.value
  rw [positionOf,positionOf,add_sub_add_right_eq_sub,w.loc.move]

theorem Gauge.jump (w : Gauge P D A₀ n₀) (x) : A₀ (x+1)=A₀ x+P := by
  obtain ⟨_,rfl⟩ := w.value
  rw [position_jump w.loc w.loop,w.length]

theorem Gauge.ordered (w : Gauge P D A₀ n₀) : Monotone A₀ := by
  intro x y i
  rw [←sub_nonneg,w.diff]
  exact intervalIntegral.integral_nonneg i fun x _ => (w.range x).1

theorem Gauge.lip (w : Gauge P D A₀ n₀) : LipschitzWith D.toNNReal A₀ := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,w.diff,←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  rw [Real.norm_eq_abs,abs_of_nonneg (w.range x).1]
  exact (w.range x).2.trans (Real.le_coe_toNNReal _)

theorem Gauge.onto (w : Gauge P D A₀ n₀) : Function.Surjective A₀ := by
  have h : 0<total n₀ := w.length.symm ▸ w.period
  have b : Function.Surjective (prim n₀) :=
    w.loc.prim_ct.surjective (w.loop.tendsto_atTop_intervalIntegral_of_pos h zero_lt_one)
      (w.loop.tendsto_atBot_intervalIntegral_of_pos h zero_lt_one)
  obtain ⟨a,rfl⟩ := w.value
  intro y
  obtain ⟨x,e⟩ := b (y-(a-total (prim n₀)))
  exact ⟨x,by rw [positionOf,e,sub_add_cancel]⟩

end Balance
end Material
end Recovery

end

/-! ## Descent of position through a collapsed spatial interval -/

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

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

def flatten (A₀ X : ℝ → ℝ) (a) := X (Function.invFun A₀ a)

structure Follows (C K : ℝ) (A₀ n₀ X : ℝ → ℝ) : Prop where
  lip : LipschitzWith C.toNNReal X
  loop : Periodic X
  pos : 0≤K
  slope : ∀ x,|deriv X x|≤K*n₀ x

theorem Follows.distance (h : Follows C K A₀ n₀ X) (w : Gauge P D A₀ n₀) (x y) :
    dist (X x) (X y)≤K*dist (A₀ x) (A₀ y) := by
  wlog i : y≤x generalizing x y
  · rw [dist_comm,dist_comm (A₀ x)]
    exact this y x (le_of_not_ge i)
  have a := LocAC.lip h.lip y x
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (w.ordered i)),w.diff,
    ←a.integral_deriv_eq_sub,←intervalIntegral.integral_const_mul]
  exact (intervalIntegral.abs_integral_le_integral_abs i).trans
    (intervalIntegral.integral_mono_on i a.intervalIntegrable_deriv.abs
      ((w.loc y x).const_mul _) (fun z _ => h.slope z))

theorem Follows.read (h : Follows C K A₀ n₀ X) (w : Gauge P D A₀ n₀) (x) :
    flatten A₀ X (A₀ x)=X x := by
  have j := h.distance w (Function.invFun A₀ (A₀ x)) x
  rw [Function.rightInverse_invFun w.onto,dist_self,mul_zero] at j
  exact dist_le_zero.mp j

theorem Follows.reparam (h : Follows C K A₀ n₀ X) (w : Gauge P D A₀ n₀) :
    LipschitzWith K.toNNReal (flatten A₀ X) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨s,rfl⟩ := w.onto x
  obtain ⟨t,rfl⟩ := w.onto y
  rw [h.read w,h.read w,Real.coe_toNNReal _ h.pos]
  exact h.distance w s t

theorem Follows.period (h : Follows C K A₀ n₀ X) (w : Gauge P D A₀ n₀) :
    Function.Periodic (flatten A₀ X) P := by
  intro x
  obtain ⟨s,rfl⟩ := w.onto x
  rw [←w.jump,h.read w,h.read w,h.loop s]

end Balance
end Material
end Recovery

end

/-! ## The two components of the phase representation -/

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

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

def phaseLip (C K : ℝ) := roof C 0*√K

theorem slope_control (p : 0<m) (r : 1/m≤K) (h : |a|≤C) (j : |b|≤C) :
    |a|≤phaseLip C K*(√m*shell 0 a b) := by
  have u := shell_nonneg 0 a b
  have v := shell_cap h j 0
  have e : 1≤√K*√m := (div_le_iff₀ (Real.sqrt_pos.mpr p)).mp (recip_sqrt p r)
  calc
    _ ≤ shell 0 a b^2 := first_shell _ _ _
    _ ≤ roof C 0*shell 0 a b := by rw [pow_two];exact mul_le_mul_of_nonneg_right v u
    _ ≤ (roof C 0*shell 0 a b)*(√K*√m) :=
      le_mul_of_one_le_right (mul_nonneg (u.trans v) u) e
    _ = _ := by unfold phaseLip;ring

theorem mass_inverse (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : t∈Icc 0 1) : 1/m₁ t≤bound c M := by
  have k := (frameAt u₁ first 0 t i).large
  rw [div_le_iff₀ (mass_limit_pos v₁ i),mul_comm]
  exact (div_le_iff₀ (zero_lt_one.trans_le k)).mp (v₁.positive_mass i)

theorem follows_both (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (ν : ℝ → Field → ℝ) (i : t∈Icc 0 1) :
    Follows C (phaseLip C (bound c M)) (potential m₁ τ ν Y₁ Y₂ t) (densityAt m₁ Y₁ Y₂ t) (lift Y₁ t) ∧
    Follows C (phaseLip C (bound c M)) (potential m₁ τ ν Y₁ Y₂ t) (densityAt m₁ Y₁ Y₂ t) (lift Y₂ t) := by
  have p : 0≤phaseLip C (bound c M) := mul_nonneg (shell_nonneg _ _ _) (Real.sqrt_nonneg _)
  have r := mass_limit_pos v₁ i
  have y := mass_inverse v₁ i
  refine ⟨⟨lip v₁.one t,period _ _,p,fun x => slope_control r y (slope_bound v₁.one t x)
    (slope_bound v₁.two t x)⟩,lip v₁.two t,period _ _,p,?_⟩
  intro x
  rw [densityAt,flip_shell]
  exact slope_control r y (slope_bound v₁.two t x) (slope_bound v₁.one t x)

def newCurve (A₃ Y : ℝ → ℝ → ℝ) (t) := flatten (A₃ t) (Y t)

theorem reparametrize (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : t∈inside T τ) :
    let A := potential m₁ τ ν Y₁ Y₂
    let X := newCurve A (lift Y₁)
    let V := newCurve A (lift Y₂)
    (∀ y,X t (A t y)=lift Y₁ t y ∧ V t (A t y)=lift Y₂ t y) ∧
    Function.Periodic (X t) P ∧ Function.Periodic (V t) P ∧
    LipschitzWith (phaseLip C (bound c M)).toNNReal (X t) ∧
    LipschitzWith (phaseLip C (bound c M)).toNNReal (V t) := by
  have w := scale_gauge v₁ d i
  obtain ⟨a,b⟩ := follows_both v₁ ν i.1
  exact ⟨fun x => ⟨a.read w x,b.read w x⟩,a.period w,b.period w,a.reparam w,b.reparam w⟩

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.scale_gauge
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.diff
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.jump
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Gauge.onto
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Follows.distance
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Follows.read
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Follows.reparam
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Follows.period
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.slope_control
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.mass_inverse
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.follows_both
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.reparametrize

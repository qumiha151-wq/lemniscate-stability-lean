import LengthGrowth.LongChords.TransportLaw

/-! # Substitution across a moving periodic seam -/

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

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

structure RegularGauge (P D δ : ℝ) (A₀ n₀ : ℝ → ℝ) : Prop extends Gauge P D A₀ n₀ where
  smooth : Continuous n₀
  pos : 0<δ
  floor : ∀ x,δ≤n₀ x

namespace RegularGauge
variable (w : RegularGauge P D δ A₀ n₀)
include w

theorem positive (x) : 0<n₀ x := w.pos.trans_le (w.floor x)

theorem equation (x) : HasDerivAt A₀ (n₀ x) x := by
  obtain ⟨a,e⟩ := w.value
  rw [e]
  exact (prime w.smooth x).add_const _

theorem lift : Phase.Pullback.Lift P δ A₀ n₀ :=
  ⟨w.period,w.pos,w.smooth,w.floor,w.equation,w.jump⟩

theorem strict : StrictMono A₀ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(w.equation x).deriv]
  exact w.positive x

theorem read (x) : flatten A₀ f (A₀ x)=f x := by
  rw [flatten,Function.leftInverse_invFun w.strict.injective x]

theorem back (x) : A₀ (Function.invFun A₀ x)=x :=
  Function.rightInverse_invFun w.onto x

theorem period_iff : Function.Periodic f P ↔ Periodic (fun x => f (A₀ x)) := by
  constructor
  · intro h x
    exact (congrArg f (w.jump x)).trans (h _)
  intro h x
  obtain ⟨y,rfl⟩ := w.onto x
  rw [←w.jump]
  exact h y

theorem flat_period (p : Periodic f) : Function.Periodic (flatten A₀ f) P := by
  rw [w.period_iff]
  simp only [w.read]
  exact p

theorem sub_int (f : ℝ → ℝ) (x y) :
    (∫ t in A₀ x..A₀ y,f t)=∫ t in x..y,f (A₀ t)*n₀ t :=
  (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg w.cont.continuousOn
    (fun x _ => w.equation x) (fun x _ => (w.positive x).le)).symm

theorem sub_finite (f : ℝ → ℝ) (x y) :
    IntervalIntegrable f volume (A₀ x) (A₀ y) ↔
    IntervalIntegrable (fun t => f (A₀ t)*n₀ t) volume x y :=
  (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg w.cont.continuousOn
    (fun x _ => w.equation x) (fun x _ => (w.positive x).le)).symm

theorem circle (i : Function.Periodic f P) :
    (∫ t in 0..P,f t)=∫ t in (0:ℝ)..1,f (A₀ t)*n₀ t := by
  rw [←w.sub_int,show A₀ 1=A₀ 0+P by simpa using w.jump 0,i.intervalIntegral_add_eq _ 0,zero_add]

theorem finite (i : Function.Periodic f P)
    (b : IntervalIntegrable (fun t => f (A₀ t)*n₀ t) volume 0 1) : LocInt f := by
  have p : Periodic (fun t => f (A₀ t)*n₀ t) := fun x => by simp only [w.jump,i _,w.loop x]
  intro x y
  obtain ⟨z,rfl⟩ := w.onto x
  obtain ⟨u,rfl⟩ := w.onto y
  exact (w.sub_finite _ _ _).mpr (full_int p b z u)

end RegularGauge

end Balance
end Material
end Recovery

end

/-! ## Absolute continuity across a shifted periodic seam -/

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

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

namespace RegularGauge

variable (w : RegularGauge P D δ A₀ n₀)
include w

theorem back_cont : Continuous (Function.invFun A₀) := by
  have i : StrictMono (Function.invFun A₀) := by
    intro x y k
    rw [←w.strict.lt_iff_lt,w.back,w.back]
    exact k
  exact (i.orderIsoOfSurjective _ (fun x => ⟨A₀ x,Function.leftInverse_invFun w.strict.injective x⟩)).continuous

theorem back_deriv (x) : HasDerivAt (Function.invFun A₀) (n₀ x)⁻¹ (A₀ x) := by
  refine HasDerivAt.of_local_left_inverse (f:=A₀) w.back_cont.continuousAt ?_ (w.positive x).ne' ?_
  · rw [Function.leftInverse_invFun w.strict.injective x]
    exact w.equation x
  exact Eventually.of_forall w.back

theorem chain (h : DifferentiableAt ℝ f x) :
    HasDerivAt (flatten A₀ f) (deriv f x/n₀ x) (A₀ x) := by
  rw [div_eq_mul_inv]
  have e : HasDerivAt f (deriv f x) (Function.invFun A₀ (A₀ x)) := by
    rw [Function.leftInverse_invFun w.strict.injective x]
    exact h.hasDerivAt
  exact e.comp (A₀ x) (w.back_deriv x)

theorem ac (p : Periodic f) (h : AbsolutelyContinuousOnInterval f 0 1) :
    LocAC (flatten A₀ f) := by
  let g := flatten A₀ (fun x => deriv f x/n₀ x)
  have e (x) : g (A₀ x)*n₀ x=deriv f x := by
    unfold g
    rw [w.read,div_mul_cancel₀ _ (w.positive x).ne']
  have k : LocInt g := by
    intro x y
    obtain ⟨x,rfl⟩ := w.onto x
    obtain ⟨y,rfl⟩ := w.onto y
    rw [w.sub_finite]
    simp only [e]
    exact full_int (deriv_loop p) h.intervalIntegrable_deriv _ _
  intro x y
  have r : flatten A₀ f=fun t => (∫ u in x..t,g u)+flatten A₀ f x := by
    funext t
    obtain ⟨v,rfl⟩ := w.onto t
    obtain ⟨a,rfl⟩ := w.onto x
    rw [w.sub_int,w.read,w.read]
    simp only [e,periodic_ftc p h,sub_add_cancel]
  rw [r]
  exact ((k x y).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval

end RegularGauge

end Balance
end Material
end Recovery

end

/-! ## Change of variables for the derivative norm -/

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

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

theorem slope_period (p : Function.Periodic f P) : Function.Periodic (deriv f) P := by
  intro x
  rw [←deriv_comp_add_const f P x,show (fun t => f (t+P))=f from funext p]

theorem capped_square (p : 0<P) (j : IntervalIntegrable g volume 0 P)
    (i : AEStronglyMeasurable f (volume.restrict (Ioc 0 P)))
    (h : ∀ᵐ x ∂volume.restrict (Ioc 0 P),|f x|≤g x) :
    IntervalIntegrable f volume 0 P ∧ (∫ x in 0..P,f x)≤∫ x in 0..P,g x := by
  have a : IntervalIntegrable f volume 0 P := by
    apply j.mono_fun'
    · rwa [uIoc_of_le p.le]
    rw [uIoc_of_le p.le]
    exact h.mono fun _ z => by simpa only [Real.norm_eq_abs] using z
  refine ⟨a,?_⟩
  rw [intervalIntegral.integral_of_le p.le,intervalIntegral.integral_of_le p.le]
  exact integral_mono_ae a.1 j.1 (h.mono fun x k => (le_abs_self _).trans k)

def wrapped (A₀ f : ℝ → ℝ) := flatten A₀ (repeatValue f)

namespace RegularGauge
variable (w : RegularGauge P D δ A₀ n₀)
include w

theorem wrapped_period (f) : Function.Periodic (wrapped A₀ f) P := w.flat_period (repeat_loop f)

theorem match_on (e : f 0=f 1) (i : x∈Icc (0:ℝ) 1) :
    wrapped A₀ f (A₀ x)=f x := (w.read _).trans (repeat_on e i)

theorem deriv_on (e : EqOn (fun u => g (A₀ u)) f (Icc 0 1))
    (i : x∈Ioo (0:ℝ) 1) (a : DifferentiableAt ℝ f x) :
    HasDerivAt g (deriv f x/n₀ x) (A₀ x) := by
  have b : (fun u => g (A₀ u))=ᶠ[𝓝 x] f := by
    filter_upwards [Icc_mem_nhds i.1 i.2] with u h
    exact e h
  have k := w.chain (a.congr_of_eventuallyEq b)
  have r : flatten A₀ (fun u => g (A₀ u))=g := funext fun y => congrArg g (w.back y)
  rw [r,b.deriv_eq] at k
  exact k

theorem wrapped_ac (e : f 0=f 1) (a : Phase.AC2 1 f) :
    Phase.AC2 P (wrapped A₀ f) ∧
      Phase.normSq P (deriv (wrapped A₀ f))≤δ⁻¹*Phase.normSq 1 (deriv f) := by
  have b := w.ac (repeat_loop f) (base_congr a.1 (repeat_on e).symm)
  have c := slope_period (w.wrapped_period f)
  let g := deriv (wrapped A₀ f)
  have j : Function.Periodic (fun x => g x^2) P := fun x => congrArg (·^2) (c x)
  have q : IntervalIntegrable (fun x => δ⁻¹*deriv f x^2) volume 0 1 := a.2.const_mul _
  have u : EqOn (fun t => wrapped A₀ f (A₀ t)) f (Icc 0 1) := fun _ => w.match_on e
  have h : ∀ᵐ x ∂clockVol, |g (A₀ x)^2*n₀ x|≤δ⁻¹*deriv f x^2 := by
    filter_upwards [interior_ae,ae_restrict_of_ae a.1.ae_differentiableAt] with x i d
    have y : g (A₀ x)=_ := (w.deriv_on u i (d (Icc_subset_uIcc (Ioo_subset_Icc_self i)))).deriv
    have r := w.positive x
    rw [y,abs_of_nonneg (by positivity),div_pow,show ∀ z : ℝ,z/n₀ x^2*n₀ x=(n₀ x)⁻¹*z by
      intro z;field_simp]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le w.pos (w.floor x)) (sq_nonneg _)
  obtain ⟨z,k⟩ := capped_square zero_lt_one q
    ((((measurable_deriv _).comp w.cont.measurable).pow_const 2).mul w.smooth.measurable |>.aestronglyMeasurable) h
  refine ⟨⟨b _ _,w.finite j z _ _⟩,?_⟩
  rw [Phase.normSq,w.circle j,Phase.normSq,←intervalIntegral.integral_const_mul]
  exact k

end RegularGauge

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.equation
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.lift
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.strict
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.circle
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.finite
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.chain
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.deriv_on
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.RegularGauge.wrapped_ac

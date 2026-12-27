import LengthGrowth.LongChords.TransportedVelocity

/-! # The effective equation in clock time, including stopped sets -/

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

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

def budgetAt (K B : ℝ) :=
  let u := amplitudeCap K B
  let v := directorCap K B
  max 0 (max (speedCap u v) (max (tangentCap u v (rootLower K))
    (max (gradCap u v 0 1) (gradCap u v 1 (2*K)))))

structure ComponentLaw (K H α : ℝ) (z₀ : Phase.Slice P) (f X : ℝ → ℝ) : Prop where
  slope : deriv X=z₀.tangent f
  sq : Phase.Sq P (z₀.velocity mean f)
  control : α*Phase.normSq P (z₀.velocity mean f)≤H
  test : ∀ d,H≤α*d →
    Phase.Time.Tested P d (fun x => -2*z₀.tangent f x) ∧
      Phase.Time.Tested P d (z₀.grad 0 1 f) ∧ Phase.Time.Tested P d (z₀.grad 1 (2*K) f)

structure PhaseLaw (K H α m : ℝ) (z₀ : Phase.Slice P) (X V : ℝ → ℝ) : Prop where
  mass : z₀.mass=m
  radius : ∀ x,1/z₀.u x^2∈Icc (1/√(2*K)) (1/rootLower K) ∧ z₀.u x^4≤2*K
  first : ComponentLaw K H α z₀ z₀.x X
  second : ComponentLaw K H α z₀ z₀.y V

namespace Layer

variable (row : Layer C K m α P D B R₀ W₁ W₂ X V A₀ n₀ L₁)
include row

theorem component (j : Rated P α (directorCap K B) f)
    (e : deriv g=row.slice.tangent f) (c : Continuous f) :
    ComponentLaw K (budgetAt K B) α row.slice f g := by
  have u : Rated P α (amplitudeCap K B) row.slice.u := row.root_rate
  obtain ⟨q,k⟩ := u.velocity j row.curve_trace.1 c
  unfold budgetAt
  dsimp only
  refine ⟨e,q,?_,?_⟩
  · exact k.trans ((le_max_left _ _).trans (le_max_right _ _))
  intro d l
  have m := le_of_max_le_right l
  have n := le_of_max_le_right m
  have b := le_of_max_le_right n
  have r : ∀ x,rootLower K≤row.slice.u x^2 := by
    intro x
    change rootLower K≤rootOn A₀ R₀ x^2
    rw [row.root_sq]
    exact row.root_floor _
  exact ⟨(u.tangent j (root_pos row.flow.band.pos) r).test (le_of_max_le_left n),
    (u.grad j 0 1).test (le_of_max_le_left b),(u.grad j 1 (2*K)).test (le_of_max_le_right b)⟩

theorem law : PhaseLaw K (budgetAt K B) α m row.slice (flatten A₀ X) (flatten A₀ V) :=
  ⟨row.mass,row.annulus,
    row.component (row.unit_rate row.pair_stress.1) row.slopes.1 row.curve_trace.2.1,
    row.component (row.unit_rate row.pair_stress.2) row.slopes.2 row.curve_trace.2.2⟩

end Layer

end Balance
end Material
end Recovery

end

/-! ## The effective equation at almost every clock time -/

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

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

def obs (P : ℝ) (φ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (s) := Phase.pair P φ (Y s)
def inPhase (m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ Y : ℝ → ℝ → ℝ) :=
  newCurve (potential m₁ τ ν Y₁ Y₂) (lift Y)
def clockRate (m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ Y U : ℝ → ℝ → ℝ)
    (s : ℝ) (φ : ℝ → ℝ) := speeds m₁ τ ν Y₁ Y₂ (lift Y) U φ s

def Represented (P α : ℝ) (Z : ℝ → ℝ) (Q : (ℝ → ℝ) → ℝ) :=
  ∀ φ,Continuous φ → Function.Periodic φ P → Q φ=α*Phase.pair P φ Z

structure ClockPosition (T P H : ℝ) (τ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
    (W : ℝ → (ℝ → ℝ) → ℝ) : Prop where
  scale : Phase.Transport.Scale T τ
  period : 0<P
  cap : 0≤H
  space : ∀ s∈inside T τ,Continuous (Y s) ∧ Function.Periodic (Y s) P ∧
    AbsolutelyContinuousOnInterval (Y s) 0 P
  time : ∀ x,ContinuousOn (fun s => Y s x) (inside T τ)
  derivative : ∀ φ,ContDiff ℝ 1 φ → Function.Periodic φ P →
    InClock T τ (obs P φ Y) (fun s => W s φ)
  frozen : ∀ᵐ s ∂clockVol,¬0<deriv τ s → ∀ φ,W s φ=0
  transport : ∀ᵐ s ∂clockVol,s∈inside T τ → 0<deriv τ s →
    ∃ Z,Represented P (deriv τ s) Z (W s) ∧ Phase.Sq P Z ∧ deriv τ s*Phase.normSq P Z≤H

structure ClockedPhase (T P K H : ℝ) (τ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ)
    (W W₀ : ℝ → (ℝ → ℝ) → ℝ) : Prop where
  pos : 0<K
  one : ClockPosition T P H τ Y₁ W
  two : ClockPosition T P H τ Y₂ W₀
  regular : ∀ᵐ s ∂clockVol,s∈inside T τ → 0<deriv τ s →
    ∃ z : Phase.Slice P, PhaseLaw K H (deriv τ s) (m₁ s) z (Y₁ s) (Y₂ s) ∧
      Represented P (deriv τ s) (z.velocity mean z.x) (W s) ∧
      Represented P (deriv τ s) (z.velocity mean z.y) (W₀ s)

theorem net_zero : netRead φ A₀ n₀ Z 0 0=0 := by
  simp [netRead,pair]

theorem clocked_phase (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    let Y := inPhase m₁ τ ν Y₁ Y₂
    let w := clockRate m₁ τ ν Y₁ Y₂
    ClockedPhase T P (bound c M) (budgetAt (bound c M) (T+M^2)) τ m₁ (Y Y₁) (Y Y₂)
      (w Y₁ (loadOne m₁ τ Y₁ Y₂)) (w Y₂ (loadTwo m₁ τ Y₁ Y₂)) := by
  let U := inPhase m₁ τ ν Y₁ Y₂
  let W := clockRate m₁ τ ν Y₁ Y₂ Y₁ (loadOne m₁ τ Y₁ Y₂)
  let W₀ := clockRate m₁ τ ν Y₁ Y₂ Y₂ (loadTwo m₁ τ Y₁ Y₂)
  let H := budgetAt (bound c M) (T+M^2)
  have r : ∀ᵐ s ∂clockVol,s∈inside T τ → 0<deriv τ s →
      ∃ z : Phase.Slice P, PhaseLaw (bound c M) H (deriv τ s) (m₁ s) z (U Y₁ s) (U Y₂ s) ∧
        Represented P (deriv τ s) (z.velocity mean z.x) (W s) ∧
        Represented P (deriv τ s) (z.velocity mean z.y) (W₀ s) := by
    filter_upwards [layer_ae v₁ d] with s b i j
    have y := b i j
    have a := y.flow
    exact ⟨y.slice,y.law,fun _ h l => y.speed_pair y.seam.1 a.local_loss.first a.dx a.space.one h l,
      fun _ h l => y.speed_pair y.seam.2.1 a.local_loss.second a.dy a.space.two h l⟩
  have f : ∀ᵐ s ∂clockVol,¬0<deriv τ s → ∀ φ,W s φ=0 ∧ W₀ s φ=0 := by
    filter_upwards [(route v₁ d).frozen,current_stop v₁] with s p q h φ
    simp only [W,W₀,clockRate,speeds,loadOne,loadTwo,(p h).1,(p h).2,q h,net_zero,and_self]
  have c₀ := (frameAt u₁ first 0 0 (left_mem_Icc.mpr zero_le_one)).large
  have z : 0≤H := le_max_left _ _
  have b := v₁.clock.scale
  have p := v₁.positive
  refine ⟨zero_lt_one.trans_le c₀,⟨b,p,z,?_,fun x => (phase_time v₁ d x).1,
    fun _ i j => (phase_transport v₁ d i j).1,f.mono fun _ u h φ => (u h φ).1,?_⟩,
    ⟨b,p,z,?_,fun x => (phase_time v₁ d x).2,fun _ i j => (phase_transport v₁ d i j).2,
      f.mono fun _ u h φ => (u h φ).2,?_⟩,r⟩
  · intro s i
    obtain ⟨_,a,_,l,_⟩ := reparametrize v₁ d i
    exact ⟨l.continuous,a,LocAC.lip l _ _⟩
  · filter_upwards [r] with s h i j
    obtain ⟨z,k,a,_⟩ := h i j
    exact ⟨_,a,k.first.sq,k.first.control⟩
  · intro s i
    obtain ⟨_,_,a,_,l⟩ := reparametrize v₁ d i
    exact ⟨l.continuous,a,LocAC.lip l _ _⟩
  filter_upwards [r] with s h i j
  obtain ⟨z,k,_,a⟩ := h i j
  exact ⟨_,a,k.second.sq,k.second.control⟩

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.component
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.law
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.clocked_phase

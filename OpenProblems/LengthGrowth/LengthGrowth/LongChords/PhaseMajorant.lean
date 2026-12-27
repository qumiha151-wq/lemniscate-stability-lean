import LengthGrowth.LongChords.TimeDomination

/-! # The derivative majorant for the recovered paths -/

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

structure Route (u₁ : Batch ps c C) (τ m₁ : ℝ → ℝ) (ν : ℝ → Field → ℝ)
    (Y₁ Y₂ U₁ U₂ : ℝ → ℝ → ℝ) : Prop where
  loss : Distribution u₁ τ m₁ ν
  ac : AbsolutelyContinuousOnInterval m₁ 0 1
  root : AbsolutelyContinuousOnInterval (fun t => √(m₁ t)) 0 1
  one : Trace C (bound c M) (T+M^2) m₁ ν Y₁ U₁
  two : Trace C (bound c M) (T+M^2) m₁ ν Y₂ U₂
  mass : ∀ᵐ t ∂clockVol,HasDerivAt m₁ (-(ν t 1)) t
  frozen : ∀ᵐ t ∂clockVol,¬0<deriv τ t → U₁ t=0 ∧ U₂ t=0
  moving : ∀ᵐ t ∂clockVol,0<deriv τ t → deriv τ t≤T+M^2 ∧
    ∃ R₀ W₁ W₂,Moving C (bound c M) (m₁ t) (deriv τ t) R₀ W₁ W₂ (Y₁ t) (Y₂ t) (ν t) ∧
      U₁ t=forcePart (m₁ t) (deriv τ t) R₀ W₁ ∧ U₂ t=forcePart (m₁ t) (deriv τ t) R₀ W₂

theorem regular_slices (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,0<deriv τ t →
      Moving C (bound c M) (m₁ t) (deriv τ t) (limitRoot m₁ Y₁ Y₂ t)
        (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) (lift Y₁ t) (lift Y₂ t) (ν t) := by
  filter_upwards [on_clock,v₁.clock.supported,dissipation v₁ d] with t i j h
  exact fun w => from_active v₁ i (j w) (h w)

theorem route (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    Route u₁ τ m₁ ν (lift Y₁) (lift Y₂)
      (forceAt m₁ τ Y₁ Y₂ (limit1 m₁ Y₁ Y₂)) (forceAt m₁ τ Y₁ Y₂ (limit2 m₁ Y₁ Y₂)) := by
  refine ⟨d,v₁.clock.ac,sqrt_cost v₁,trace v₁ d v₁.one (.inl ⟨rfl,rfl⟩),
    trace v₁ d v₁.two (.inr ⟨rfl,rfl⟩),?_,?_,?_⟩
  · filter_upwards [decay v₁ d,interior_ae] with t a b
    exact a b
  · filter_upwards [v₁.clock.speed_range] with t h
    intro j
    have w := h.1.antisymm (le_of_not_gt j)
    constructor <;> funext x <;> simp [forceAt,forcePart,←w]
  filter_upwards [v₁.clock.speed_range,regular_slices v₁ d] with t h k
  exact fun i => ⟨h.2,_,_,_,k i,rfl,rfl⟩

theorem Route.slice (r : Route u₁ τ m₁ ν Y₁ Y₂ U₁ U₂) (t) : Slice C (Y₁ t) (Y₂ t) := by
  exact ⟨(show 0≤1/√c by positivity).trans u₁.inverse,r.one.space t,r.two.space t,r.one.loop t,r.two.loop t⟩

end Balance
end Material
end Recovery

end

/-! ## An upper bound for the phase derivative after correcting the scale -/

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

def majorant (L C B κ : ℝ) (χ m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ)
    (h t : ℝ) :=
  if 0<deriv τ t then deriv (measureChord κ h χ m₁ Y₁ Y₂) t
  else heldRate κ h L C B χ (m₁ t) (ν t) (Y₁ t) (Y₂ t)

theorem Route.meas (r : Route u₁ τ m₁ ν Y₁ Y₂ U₁ U₂) (k : 0<κ) (j : ContDiff ℝ 1 χ)
    (l : Periodic χ) (L h) (p : 0<h) :
    AEMeasurable (majorant L C (T+M^2) κ χ m₁ τ ν Y₁ Y₂ h) clockVol := by
  have a := held_meas r.loss r.ac r.one.motion r.two.motion r.slice j l k p L (T+M^2)
  have i := measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_deriv τ)
  apply (((measurable_deriv (measureChord κ h χ m₁ Y₁ Y₂)).aemeasurable.indicator i).add
    (a.indicator i.compl)).congr
  apply Eventually.of_forall
  intro t
  by_cases e : 0<deriv τ t <;> simp [majorant,Set.indicator,e]

theorem Route.differentiate (r : Route u₁ τ m₁ ν Y₁ Y₂ U₁ U₂) (k : 0<κ)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ) :
    ∀ᵐ t ∂clockVol,∀ h,deriv (measureChord κ h χ m₁ Y₁ Y₂) t=
      chordRate κ h χ (m₁ t) (ν t) (Y₁ t) (Y₂ t) (U₁ t) (U₂ t) := by
  filter_upwards [r.one.simultaneous,r.two.simultaneous,r.mass] with t a b h
  exact fun v => (chord_deriv r.one r.two a b h k j.continuous l v).deriv

theorem Route.estimate (r : Route u₁ τ m₁ ν Y₁ Y₂ U₁ U₂) (k : 0<κ)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ) (n : ∀ x,0≤χ x) {L : NNReal} (i : LipschitzWith L χ)
    (h) (p : 0<h) :
    ∀ᵐ t ∂clockVol,deriv (measureChord κ h χ m₁ Y₁ Y₂) t-
      h*timeslope (stopped κ χ m₁ τ ν Y₁ Y₂) h t≤majorant L C (T+M^2) κ χ m₁ τ ν Y₁ Y₂ h t := by
  filter_upwards [r.one.rows,r.differentiate k j l,r.frozen] with t a e f
  rw [stopped_rate (r.slice t) k p a.pos,stopFactor,majorant]
  split
  · simp
  next w =>
    rw [e,(f w).1,(f w).2]
    exact stopped_le (r.slice t) a.pos a.mass k p j l n i

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.regular_slices
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.route
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Route.slice
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Route.meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Route.differentiate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Route.estimate

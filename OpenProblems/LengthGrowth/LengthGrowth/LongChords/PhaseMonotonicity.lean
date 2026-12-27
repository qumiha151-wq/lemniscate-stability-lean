import LengthGrowth.LongChords.PhaseMajorant

/-! # Time integration of the weighted phase inequality -/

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

def partialRate (χ m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ U₁ U₂ : ℝ → ℝ → ℝ)
    (κ t : ℝ) :=
  if 0<deriv τ t then movingRate κ χ (m₁ t) (ν t) (Y₁ t) (Y₂ t) (U₁ t) (U₂ t)
  else heldStep κ χ (m₁ t) (ν t) (Y₁ t) (Y₂ t)

def fullRate (χ m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ U₁ U₂ : ℝ → ℝ → ℝ)
    (t : ℝ) :=
  if 0<deriv τ t then limitingRate χ (m₁ t) (ν t) (Y₁ t) (Y₂ t) (U₁ t) (U₂ t)
  else carry χ (m₁ t) (ν t) (Y₁ t) (Y₂ t)

theorem Route.first_pass (r : Route u₁ τ m₁ ν Y₁ Y₂ U₁ U₂) (k : 0<κ)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ) {L : NNReal} (i : LipschitzWith L χ) :
    Dominated (max (movingBudget κ L C (bound c M) (T+M^2) χ)
        (heldBudget κ L C (bound c M) (T+M^2) χ))
      (majorant L C (T+M^2) κ χ m₁ τ ν Y₁ Y₂) (partialRate χ m₁ τ ν Y₁ Y₂ U₁ U₂ κ) := by
  refine ⟨r.meas k j l L,?_,?_⟩
  · filter_upwards [r.one.rows,r.differentiate k j l,r.moving] with t a d f
    intro h p
    rw [majorant]
    split
    next e =>
      obtain ⟨z,_,_,_,q,u,v⟩ := f e
      rw [d h,u,v]
      exact le_max_of_le_left (moving_budget q a.pos z k p.1 j i l)
    exact le_max_of_le_right (held_budget (r.slice t) a.pos a.cap a.mass a.inverse j l k p L)
  filter_upwards [r.one.rows,r.two.rows,r.differentiate k j l,r.moving] with t a b d f
  by_cases e : 0<deriv τ t
  · obtain ⟨_,_,_,_,q,_,_⟩ := f e
    simp only [majorant,partialRate,if_pos e,d]
    exact moving_limit q a.pos a.cap k j i l a.rate.1 b.rate.1
  simp only [majorant,partialRate,if_neg e]
  exact held_limit (r.slice t) a.pos a.cap k j l L _

theorem Route.second_pass (r : Route u₁ τ m₁ ν Y₁ Y₂ U₁ U₂)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ) {L : NNReal} (i : LipschitzWith L χ) :
    Dominated (max (movingFinal L C (bound c M) (T+M^2) χ) (heldFinal C (bound c M) (T+M^2) χ))
      (partialRate χ m₁ τ ν Y₁ Y₂ U₁ U₂) (fullRate χ m₁ τ ν Y₁ Y₂ U₁ U₂) := by
  refine ⟨fun _ k => (r.first_pass k j l i).last.aemeasurable,?_,?_⟩
  · filter_upwards [r.one.rows,r.moving] with t a f
    intro κ k
    rw [partialRate]
    split
    next e =>
      obtain ⟨z,_,_,_,q,u,v⟩ := f e
      rw [u,v]
      exact le_max_of_le_left (moving_final q a.pos z k j i l)
    exact le_max_of_le_right (held_final (r.slice t) a.pos a.cap a.mass a.inverse j l k)
  filter_upwards [r.one.rows,r.two.rows,r.moving] with t a b f
  by_cases e : 0<deriv τ t
  · obtain ⟨_,_,_,_,q,_,_⟩ := f e
    simp only [partialRate,fullRate,if_pos e]
    exact moving_end q a.pos a.cap j i l a.rate.1 b.rate.1
  simp only [partialRate,fullRate,if_neg e]
  exact held_end (r.slice t) a.pos a.cap j l _

end Balance
end Material
end Recovery

end

/-! ## The time integral of the weighted phase -/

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

def phaseAt (χ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (κ t : ℝ) :=
  √(m₁ t)*total (fine κ χ (Y₁ t) (Y₂ t))

theorem Route.integrated (r : Route u₁ τ m₁ ν Y₁ Y₂ U₁ U₂)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ) (n : ∀ x,0≤χ x) :
    Integrable (fullRate χ m₁ τ ν Y₁ Y₂ U₁ U₂) clockVol ∧
    ∀ a b,0≤a → b≤1 → a≤b →
      phaseAt χ m₁ Y₁ Y₂ 0 b-phaseAt χ m₁ Y₁ Y₂ 0 a≤
        ∫ t in Ioc a b,fullRate χ m₁ τ ν Y₁ Y₂ U₁ U₂ t ∂clockVol := by
  have i : LipschitzWith ‖field (deriv χ)‖₊ χ := by
    apply lipschitzWith_of_nnnorm_deriv_le (j.differentiable (by decide))
    intro x
    apply NNReal.coe_le_coe.mp
    exact (Real.norm_eq_abs _).trans_le (periodic_size (j.continuous_deriv le_rfl) (deriv_loop l) x)
  have d := r.second_pass j l i
  refine ⟨d.last,?_⟩
  intro a b z o e
  have y (t) : Tendsto (fun κ => phaseAt χ m₁ Y₁ Y₂ κ t) (𝓝[>] 0)
      (𝓝 (phaseAt χ m₁ Y₁ Y₂ 0 t)) :=
    (fine_total (r.slice t) j.continuous l).const_mul _
  apply d.finish (G:=phaseAt χ m₁ Y₁ Y₂) _ (y a) (y b)
  intro κ k
  obtain ⟨_,s⟩ := stopped_control r.loss r.ac r.one r.two k χ
  apply s.estimate (G:=fun h => measureChord κ h χ m₁ Y₁ Y₂) (r.first_pass k j l i)
    (fun h _ => chord_ac r.one r.two r.root k j.continuous l h) (r.estimate k j l n i) _ z o e
  exact fun t _ => (edge_total (r.slice t) j.continuous l κ).const_mul _

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Route.first_pass
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Route.second_pass
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Route.integrated

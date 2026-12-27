import LengthGrowth.LongChords.MacroscopicPhase

/-! # Equality in the local dissipation bound at interior moving times -/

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

def inside (T : ℝ) (τ : ℝ → ℝ) := {s | s∈Icc (0:ℝ) 1 ∧ τ s∈Ioo 0 T}

theorem inside_strict (u : Phase.Transport.Scale T τ) (i : s∈inside T τ) : s∈Ioo 0 1 :=
  ⟨lt_of_le_of_ne i.1.1 (by rintro rfl;exact i.2.1.ne (u.start.symm)),
    lt_of_le_of_ne i.1.2 (by rintro rfl;exact i.2.2.ne u.finish)⟩

theorem inside_open (u : Phase.Transport.Scale T τ) : IsOpen (inside T τ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t i
  have k := inside_strict u i
  have m := Icc_mem_nhds k.1 k.2
  exact inter_mem m ((u.cont.continuousAt m) (isOpen_Ioo.mem_nhds i.2))

theorem inside_between (u : Phase.Transport.Scale T τ) (i : a∈inside T τ) (j : b∈inside T τ)
    (l : t∈Icc a b) : t∈inside T τ := by
  have y : t∈Icc (0:ℝ) 1 := ⟨i.1.1.trans l.1,l.2.trans j.1.2⟩
  exact ⟨y,i.2.1.trans_le (u.ordered i.1 y l.1),(u.ordered y j.1 l.2).trans_lt j.2.2⟩

theorem zero_inside (u : Phase.Transport.Scale T τ) (i : Integrable f clockVol)
    (z : ∀ a∈inside T τ,∀ b∈inside T τ,a≤b → (∫ t in Ioc a b,f t ∂clockVol)=0) :
    ∀ᵐ s ∂clockVol,s∈inside T τ → f s=0 := by
  have q := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr i
  have e {a b} (k : a∈inside T τ) (l : b∈inside T τ) (m : a≤b) : prim f a=prim f b := by
    have r := z _ k _ l m
    rw [clock_on k.1.1 l.1.2,←intervalIntegral.integral_of_le m] at r
    have y := intervalIntegral.integral_add_adjacent_intervals
      (q.mono_set (show uIcc (0:ℝ) a ⊆ uIcc 0 1 by
        rw [uIcc_of_le k.1.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right k.1.2))
      (q.mono_set (show uIcc a b ⊆ uIcc (0:ℝ) 1 by
        rw [uIcc_of_le m,uIcc_of_le zero_le_one];exact Icc_subset_Icc k.1.1 l.1.2))
    rwa [r,add_zero] at y
  filter_upwards [ae_restrict_of_ae q.ae_hasDerivAt_integral] with s w
  intro k
  have m : HasDerivAt (prim f) 0 s := by
    apply (hasDerivAt_const s (prim f s)).congr_of_eventuallyEq
    filter_upwards [(inside_open u).mem_nhds k] with y l
    rcases le_total y s with h|h
    · exact e l k h
    exact (e k l h).symm
  exact (w (Icc_subset_uIcc k.1) 0 left_mem_uIcc).unique m

theorem drift_zero (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,t∈inside T τ → driftRate (fun _ => 1) m₁ τ ν Y₁ Y₂ t=0 := by
  obtain ⟨i,e⟩ := phase_inequality v₁ d
  apply zero_inside v₁.clock.scale i
  intro a h b k l
  have j := e a b h.1.1 k.1.2 l
  rw [interior_phase v₁ d k.1 k.2,interior_phase v₁ d h.1 h.2,sub_self] at j
  exact le_antisymm (integral_nonpos_of_ae (ae_restrict_of_ae (drift_sign v₁ d))) j

end Balance
end Material
end Recovery

end

/-! ## Equality of the local loss and the weak phase rate -/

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

def current (m₁ τ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t) :=
  phaseFlux (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t)
    (forceAt m₁ τ Y₁ Y₂ (limit1 m₁ Y₁ Y₂) t) (forceAt m₁ τ Y₁ Y₂ (limit2 m₁ Y₁ Y₂) t)

def costAt (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t) :=
  squareCost (m₁ t) (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t)

theorem no_deficit (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,t∈inside T τ → 0<deriv τ t →
      ∀ g : ℝ → ℝ,Continuous g → ν t (field g)=deriv τ t*pair g (costAt m₁ Y₁ Y₂ t) := by
  filter_upwards [regular_slices v₁ d,drift_zero v₁ d,v₁.clock.speed_range] with t a z j
  intro w h g u
  have e := z w
  have r := a h
  unfold driftRate fullRate forceAt at e
  rw [if_pos h,r.unweighted (d.positive t) j.2,div_eq_zero_iff,neg_eq_zero] at e
  exact sub_eq_zero.mp (r.rigidity (d.positive t) (e.resolve_right two_ne_zero) g u)

theorem current_stop (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) :
    ∀ᵐ t ∂clockVol,¬0<deriv τ t → current m₁ τ Y₁ Y₂ t=0 := by
  filter_upwards [v₁.clock.speed_range] with t l
  intro i
  have e := le_antisymm (le_of_not_gt i) l.1
  funext x
  simp [current,phaseFlux,forceAt,forcePart,e]

def weightedRate (φ m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t) :=
  flux (ν t) (fine 0 φ (lift Y₁ t) (lift Y₂ t))/√(m₁ t)+pair φ (current m₁ τ Y₁ Y₂ t)

theorem interior_rate (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ) :
    ∀ᵐ t ∂clockVol,t∈inside T τ →
      driftRate χ m₁ τ ν Y₁ Y₂ t= -weightedRate (deriv χ) m₁ τ ν Y₁ Y₂ t := by
  filter_upwards [regular_slices v₁ d,no_deficit v₁ d,v₁.clock.speed_range,
    current_stop v₁] with t a z b s
  intro w
  unfold driftRate fullRate forceAt weightedRate
  split
  next h =>
    have r := a h
    have i : LipschitzWith ‖field (deriv χ)‖₊ χ := by
      apply lipschitzWith_of_nnnorm_deriv_le (j.differentiable (by decide))
      intro x
      apply NNReal.coe_le_coe.mp
      exact (Real.norm_eq_abs _).trans_le (periodic_size (j.continuous_deriv le_rfl) (deriv_loop l) x)
    have e := z w h _ (weight_cont r.local_loss.data j.continuous)
    rw [r.rate (d.positive t) b.2 j i l,deficit,e]
    unfold costAt current forceAt carry
    ring
  next h =>
    rw [s h]
    simp [pair,carry,neg_div]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.inside_open
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.inside_between
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.zero_inside
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.drift_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.no_deficit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.current_stop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.interior_rate

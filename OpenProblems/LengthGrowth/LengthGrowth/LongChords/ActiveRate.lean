import LengthGrowth.LongChords.ActiveTransport

/-! # Domination across the two active limits -/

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

theorem functional_size (u : Positive B L₁) (b : 0≤B) (i : Continuous f)
    (p : ∀ x,|f x|≤D) : |L₁ (field f)|≤B*D := by
  have e := (abs_nonneg _).trans (p 0)
  apply (u.bound _).trans
  apply mul_le_mul_of_nonneg_left _ b
  exact ((field f).norm_le e).mpr fun x => by
    rw [Real.norm_eq_abs,field_eq i.continuousOn]
    exact p _

theorem excess_size (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ)
    (p : 0<h) (x) :
    |excess κ h χ X V x|≤‖field χ‖*(C/√κ)+‖field χ‖*roof C κ := by
  apply (abs_sub _ _).trans
  apply add_le_add _ (edge_bound d i l κ h x)
  have v : ‖packet κ h χ X V x‖≤‖field χ‖*(C/√κ/h)*|x-(x-h)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y _
    rw [Real.norm_eq_abs,sample_mul,abs_mul]
    exact mul_le_mul (periodic_size i l _) (sample_one_cap d k p _) (abs_nonneg _) (norm_nonneg _)
  rwa [Real.norm_eq_abs,sub_sub_cancel,abs_of_pos p,mul_assoc,div_mul_cancel₀ _ p.ne'] at v

theorem tangent_size (d : Slice C X V) (i : Continuous χ) (l : Periodic χ)
    (k : κ∈Ioc (0:ℝ) 1) (x) :
    |tangentExcess κ χ X V x|≤‖field χ‖*(1/2)+‖field χ‖*roof C 1/2 := by
  have a : |fine κ χ X V x/2-tangentWork κ χ X V x|≤‖field χ‖*(1/2) := by
    rw [fine,tangentWork,mul_div_assoc,←mul_sub,abs_mul]
    have r := Real.sqrt_le_sqrt k.2
    rw [Real.sqrt_one] at r
    exact mul_le_mul (periodic_size i l _) ((tilt_error k.1 _ _).trans (by gcongr))
      (abs_nonneg _) (norm_nonneg _)
  have b : |fine κ χ X V x|≤‖field χ‖*roof C 1 :=
    (fine_bound d i l κ x).trans (mul_le_mul_of_nonneg_left (roof_mono k.1.le k.2 _) (norm_nonneg _))
  rw [tangentExcess,abs_sub_comm,show fine κ χ X V x-tangentWork κ χ X V x=
    fine κ χ X V x/2-tangentWork κ χ X V x+fine κ χ X V x/2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add a (div_le_div_of_nonneg_right b (by norm_num))

end Balance
end Material
end Recovery

end

/-! ## Domination for the limit of the chord length parameter -/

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

def movingBudget (κ L C K B : ℝ) (χ : ℝ → ℝ) :=
  (B*(‖field χ‖*(C/√κ)+‖field χ‖*roof C κ)+
    B*(‖field χ‖*roof C κ/2+‖field χ‖*(C/√κ))+
    4*B*(‖field (deriv χ)‖*roof C κ)+K*(2*velocityBudget (√κ) L K B χ))*√K

def movingFinal (L C K B : ℝ) (χ : ℝ → ℝ) :=
  (B*(‖field χ‖*(1/2)+‖field χ‖*roof C 1/2)+B*(‖field χ‖*(1/2))+
    4*B*(‖field (deriv χ)‖*roof C 1)+K*(2*velocityBudget (minSlope K) L K B χ))*√K

theorem moving_budget (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (b : α≤B)
    (k : 0<κ) (p : 0<h) {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ) :
    |chordRate κ h χ m L₁ X V (forcePart m α R₀ W₁) (forcePart m α R₀ W₂)|≤
      movingBudget κ L C K B χ := by
  have r := d.band.mpos
  have a := d.space
  have z := d.local_loss.speed.le.trans b
  have y : |L₁ 1|≤B := by simpa using u.bound 1
  have v := j.continuous_deriv le_rfl
  have q := split_rate u k j l a.one a.two a.left a.right r (forcePart m α R₀ W₁) (forcePart m α R₀ W₂) h
  rw [mul_comm (√m),←eq_div_iff (Real.sqrt_pos.mpr r).ne'] at q
  rw [q]
  apply over_root r d.band.recip
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos r]
  refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_))
    (mul_le_mul d.band.mass.2 (exertion_paid d u b k p i l) (abs_nonneg _) d.band.pos.le)
  · rw [abs_mul]
    exact add_le_add (functional_size u z (excess_ct a k j.continuous h)
      (excess_size a j.continuous l k p)) (mul_le_mul y (mean_bound a j.continuous l k p)
        (abs_nonneg _) z)
  exact flux_size u z ((edge_ct v a.one.continuous a.two.continuous κ h).intervalIntegrable _ _)
    (edge_bound a v (deriv_loop l) κ h)

end Balance
end Material
end Recovery

end

/-! ## Domination when the phase regularization vanishes -/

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

theorem moving_final (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (b : α≤B)
    (k : κ∈Ioc (0:ℝ) 1) {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ) :
    |movingRate κ χ m L₁ X V (forcePart m α R₀ W₁) (forcePart m α R₀ W₂)|≤
      movingFinal L C K B χ := by
  have r := d.band.mpos
  have a := d.space
  have z := d.local_loss.speed.le.trans b
  have y : |L₁ 1|≤B := by simpa using u.bound 1
  have v := j.continuous_deriv le_rfl
  have f : Continuous (tangentExcess κ χ X V) :=
    (excess_joint d j.continuous).comp (continuous_const.prodMk continuous_id)
  apply over_root r d.band.recip
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos r]
  refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_))
    (mul_le_mul d.band.mass.2 (fineWork_paid d u b κ j i l) (abs_nonneg _) d.band.pos.le)
  · rw [abs_mul]
    apply add_le_add (functional_size u z f (tangent_size a j.continuous l k))
    apply mul_le_mul y _ (abs_nonneg _) z
    have e := Real.sqrt_le_sqrt k.2
    rw [Real.sqrt_one] at e
    apply (offset_bound a j.continuous l k.1).trans
    gcongr
  have t := fine_bound a v (deriv_loop l) κ
  exact flux_size u z (bounded_int (fine_meas v _ _ _) t)
    (fun x => (t x).trans (mul_le_mul_of_nonneg_left (roof_mono k.1.le k.2 C) (norm_nonneg _)))

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.functional_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.excess_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tangent_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.moving_budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.moving_final

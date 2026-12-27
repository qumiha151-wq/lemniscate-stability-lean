import LengthGrowth.LongChords.VariationBounds

/-! # Limits controlled by the local dissipation -/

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

def minSlope (K : ℝ) := √((1/K)/(2*K))

theorem minSlope_pos (a : 0<K) : 0<minSlope K := by unfold minSlope; positivity

theorem Moving.floor (d : Moving C K m α R₀ W₁ W₂ X V L₁) (x) (i : x∈Icc 0 1) (κ) :
    minSlope K≤shell κ (deriv X x) (deriv V x) := by
  have p := d.band.pos
  have s := d.local_loss.data.pos x
  have k := d.band.mpos
  apply Real.sqrt_le_sqrt
  have a : (1/K)/(2*K)≤m/R₀ x^2 :=
    div_le_div₀ k.le d.band.mass.1 (by positivity) (d.band.range x).2
  apply a.trans
  rw [d.length i]
  exact (Real.sqrt_sq (by positivity : 0≤m/R₀ x^2)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

theorem variation_weak (d : AxisPair X V) (p : 0<δ)
    (k : ∀ x∈Icc 0 1,∀ κ,δ≤shell κ (deriv X x) (deriv V x))
    {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ)
    (a : Phase.Sq 1 R) :
    Tendsto (fun κ => pair (variation κ χ (deriv X) (deriv V)) R) (𝓝[>] 0)
      (𝓝 (pair (variation 0 χ (deriv X) (deriv V)) R)) := by
  have v (κ) := variation_size d p (fun x t => k x t κ) j i l
  apply weak_limit (Eventually.of_forall fun κ => (v κ).1) a
    (Eventually.of_forall fun κ => (v κ).2) (v 0).1
  filter_upwards [on_clock] with x t
  exact variation_point (p.trans_le (k x t 0)) χ

def fineWork (κ : ℝ) (χ X V R Z : ℝ → ℝ) :=
  -pair (variation κ χ (deriv X) (deriv V)) R-pair (variation κ χ (deriv V) (deriv X)) Z

theorem exertion_limit (d : AxisPair X V) (k : 0<κ) {L : NNReal}
    (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ) (a : Phase.Sq 1 R)
    (b : Phase.Sq 1 Z) :
    Tendsto (fun h => exertion κ h χ X V R Z) (𝓝[>] 0) (𝓝 (fineWork κ χ X V R Z)) := by
  unfold fineWork
  rw [sub_eq_add_neg]
  exact (adj_weak d k j i l a).add (adj_weak d.flip k j i l b)

theorem fineWork_limit (d : Moving C K m α R₀ W₁ W₂ X V L₁) {L : NNReal}
    (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ)
    (a : Phase.Sq 1 R) (b : Phase.Sq 1 Z) :
    Tendsto (fun κ => fineWork κ χ X V R Z) (𝓝[>] 0) (𝓝 (fineWork 0 χ X V R Z)) := by
  have v := minSlope_pos d.band.pos
  exact (variation_weak d.axes v d.floor j i l a).neg.sub
    (variation_weak d.axes.flip v (fun x t κ => by rw [flip_shell];exact d.floor x t κ) j i l b)

end Balance
end Material
end Recovery

end

/-! ## The local dissipation pays for both limits of the force -/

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

def velocityBudget (δ L K B : ℝ) (χ : ℝ → ℝ) :=
  B*(3*intercept δ L^2)+3*multiplier δ χ^2*(inverseCost K*driftPrice K B)+forcePrice K B

theorem Moving.cost (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁)
    (b : α≤B) (δ L χ) :
    α*linearCost δ L χ X V+forcePrice K B≤velocityBudget δ L K B χ := by
  have v := d.paid u
  unfold diffSq total at v
  rw [intervalIntegral.integral_add d.sq.1.2 d.sq.2.2] at v
  unfold velocityBudget linearCost
  rw [mul_add,mul_left_comm α (3*multiplier δ χ^2)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right b (by positivity))
    (mul_le_mul_of_nonneg_left v (by positivity))) le_rfl

theorem paid_pair {δ L : ℝ} {χ : ℝ → ℝ}
    (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (b : α≤B)
    (j : AxisChoice J g W₁ W₂) (a : Phase.Sq 1 f)
    (w : energy₁ f≤linearCost δ L χ X V) :
    |pair f (forcePart m α R₀ g)|≤velocityBudget δ L K B χ := by
  have r := d.local_loss
  obtain ⟨p,y⟩ := single_response r u d.band j
  have e : pair f (forcePart m α R₀ g)=α*pair f (response m R₀ g) := by
    unfold forcePart pair
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => mul_left_comm _ _ _
  rw [e,abs_mul,abs_of_pos r.speed]
  apply (mul_le_mul_of_nonneg_left (pair_size a p) r.speed.le).trans
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left w r.speed.le) y).trans (d.cost u b _ _ _)

theorem flip_linear (δ L χ X V) : linearCost δ L χ V X=linearCost δ L χ X V := by
  unfold linearCost
  rw [add_comm (energy₁ _)]

theorem exertion_paid (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (b : α≤B)
    (k : 0<κ) (p : 0<h) {L : NNReal} (i : LipschitzWith L χ) (l : Periodic χ) :
    |exertion κ h χ X V (forcePart m α R₀ W₁) (forcePart m α R₀ W₂)|≤
      2*velocityBudget (√κ) L K B χ := by
  rw [two_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact paid_pair d u b (J:=first) (.inl ⟨rfl,rfl⟩) (d.axes.momentum k i.continuous h)
      (adj_energy k p i l d.first d.second d.cx d.cy d.space.left d.space.right d.sq.1 d.sq.2)
  apply paid_pair d u b (J:=second) (.inr ⟨rfl,rfl⟩) (d.axes.flip.momentum k i.continuous h)
  rw [←flip_linear]
  exact adj_energy k p i l d.second d.first d.cy d.cx d.space.right d.space.left d.sq.2 d.sq.1

theorem fineWork_paid (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (b : α≤B)
    (κ) {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ) :
    |fineWork κ χ X V (forcePart m α R₀ W₁) (forcePart m α R₀ W₂)|≤
      2*velocityBudget (minSlope K) L K B χ := by
  have v := minSlope_pos d.band.pos
  obtain ⟨r,y⟩ := variation_size d.axes v (fun x t => d.floor x t κ) j i l
  obtain ⟨s,z⟩ := variation_size d.axes.flip v
    (fun x t => show minSlope K≤shell κ (deriv V x) (deriv X x) by rw [flip_shell];exact d.floor x t κ) j i l
  rw [flip_linear (minSlope K) L χ X V] at z
  rw [two_mul]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  exact add_le_add (paid_pair d u b (J:=first) (.inl ⟨rfl,rfl⟩) r y)
    (paid_pair d u b (J:=second) (.inr ⟨rfl,rfl⟩) s z)

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.minSlope_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.floor
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.variation_weak
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.exertion_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.fineWork_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.paid_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flip_linear
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.exertion_paid
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.fineWork_paid

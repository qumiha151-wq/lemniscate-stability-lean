import LengthGrowth.LongChords.RadialWork

/-! # The phase deficit and its equality case -/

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

theorem phaseFlux_int (d : Data m R₀ W₁ W₂) (a : Phase.Sq 1 R) (b : Phase.Sq 1 Z) :
    IntervalIntegrable (phaseFlux R₀ W₁ W₂ R Z) volume 0 1 := by
  have i := (a.1.continuousOn_mul d.one.continuousOn).add (b.1.continuousOn_mul d.two.continuousOn)
  have u : Continuous (fun x => (2*R₀ x)⁻¹) :=
    (continuous_const.mul d.root).inv₀ fun x => (mul_pos two_pos (d.pos x)).ne'
  unfold phaseFlux
  simp only [div_eq_mul_inv]
  exact i.mul_continuousOn u.continuousOn

theorem weight_cont (d : Data m R₀ W₁ W₂) (i : Continuous χ) :
    Continuous (weighted χ R₀) := i.div d.root fun x => (d.pos x).ne'

theorem Moving.work_eq (d : Moving C K m α R₀ W₁ W₂ X V L₁) {L : NNReal}
    (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ)
    (a : Phase.Sq 1 (forcePart m α R₀ W₁)) (b : Phase.Sq 1 (forcePart m α R₀ W₂)) :
    let R := forcePart m α R₀ W₁
    let Z := forcePart m α R₀ W₂
    √m*fineWork 0 χ X V R Z= -pair (deriv χ) (phaseFlux R₀ W₁ W₂ R Z)+
      α/2*pair (weighted χ R₀) (squareCost m R₀ W₁ W₂) := by
  have v := minSlope_pos d.band.pos
  have t := (variation_size d.axes v (fun x s => d.floor x s 0) j i l).1.prod a
  have w := (variation_size d.axes.flip v
    (fun x s => show minSlope K≤shell 0 (deriv V x) (deriv X x) by rw [flip_shell];exact d.floor x s 0)
      j i l).1.prod b
  have y := d.local_loss
  have e := (phaseFlux_int y.data a b).continuousOn_mul (j.continuous_deriv le_rfl).continuousOn
  have f := y.integrable.continuousOn_mul (weight_cont y.data j.continuous).continuousOn
  have g := d.cost_eq j
  dsimp only [localWork] at g
  have k := intervalIntegral.integral_congr_ae_restrict (a:=(0:ℝ)) (b:=1) (μ:=volume)
    (by rw [uIoc_of_le zero_le_one]; exact g :
      (fun x => -√m*(variation 0 χ (deriv X) (deriv V) x*forcePart m α R₀ W₁ x)-
        √m*(variation 0 χ (deriv V) (deriv X) x*forcePart m α R₀ W₂ x)) =ᵐ[volume.restrict (uIoc (0:ℝ) 1)]
      fun x => -(deriv χ x*phaseFlux R₀ W₁ W₂ (forcePart m α R₀ W₁) (forcePart m α R₀ W₂) x)+
        α/2*(weighted χ R₀ x*squareCost m R₀ W₁ W₂ x))
  rw [intervalIntegral.integral_sub (t.const_mul _) (w.const_mul _),
    intervalIntegral.integral_add (show IntervalIntegrable
      (fun x => -(deriv χ x*phaseFlux R₀ W₁ W₂ (forcePart m α R₀ W₁) (forcePart m α R₀ W₂) x))
      volume 0 1 from e.neg) (f.const_mul _),intervalIntegral.integral_neg] at k
  simp only [intervalIntegral.integral_const_mul] at k
  dsimp only [fineWork,pair]
  rw [←k]
  ring

end Balance
end Material
end Recovery

end

/-! ## Weighted active rate including the local deficit -/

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

def deficit (L₁ : Field → ℝ) (α : ℝ) (f q : ℝ → ℝ) :=
  L₁ (field q)-α*pair q f

theorem Moving.rate (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (z : α≤B)
    {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ) :
    let R := forcePart m α R₀ W₁
    let Z := forcePart m α R₀ W₂
    limitingRate χ m L₁ X V R Z=carry χ m L₁ X V-
      pair (deriv χ) (phaseFlux R₀ W₁ W₂ R Z)-
      deficit L₁ α (squareCost m R₀ W₁ W₂) (weighted χ R₀)/2 := by
  have q := d.local_loss
  have p := q.data.mass
  have a := (force_budget q u d.band (J:=Geometry.first) (.inl ⟨rfl,rfl⟩) z).1
  have b := (force_budget q u d.band (J:=Geometry.second) (.inr ⟨rfl,rfl⟩) z).1
  dsimp only [limitingRate,carry,deficit]
  rw [d.excess j.continuous,u.scale,add_div,mul_div_right_comm,
    show m/√m=√m by rw [div_eq_iff (Real.sqrt_pos.mpr p).ne',←pow_two,Real.sq_sqrt p.le],
    d.work_eq j i l a b]
  field_simp
  ring

theorem Moving.nonneg (d : Moving C K m α R₀ W₁ W₂ X V L₁)
    (j : Continuous χ) (h : ∀ x∈Icc 0 1,0≤χ x) :
    0≤deficit L₁ α (squareCost m R₀ W₁ W₂) (weighted χ R₀) :=
  sub_nonneg.mpr (d.local_loss.bound _ (weight_cont d.local_loss.data j)
    fun x k => div_nonneg (h x k) (d.local_loss.data.pos x).le)

end Balance
end Material
end Recovery

end

/-! ## The unweighted deficit and equality on all spatial tests -/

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

theorem deficit_line (u : Positive B L₁) (i : Continuous f) (j : Continuous g)
    (p : IntervalIntegrable Z volume 0 1) (a α) :
    deficit L₁ α Z (fun x => a*f x-g x)=a*deficit L₁ α Z f-deficit L₁ α Z g := by
  have e : field (fun x => a*f x-g x)=a • field f-field g := by
    ext x
    rw [field_eq (v:=fun x => a*f x-g x) ((continuous_const.mul i).sub j).continuousOn,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,field_eq i.continuousOn,field_eq j.continuousOn,smul_eq_mul]
  unfold deficit pair
  rw [e,u.sub,u.scale]
  simp only [sub_mul,mul_assoc]
  rw [intervalIntegral.integral_sub ((p.continuousOn_mul i.continuousOn).const_mul _)
    (p.continuousOn_mul j.continuousOn),intervalIntegral.integral_const_mul]
  ring

theorem Moving.rigidity (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁)
    (n : deficit L₁ α (squareCost m R₀ W₁ W₂) (weighted (fun _ => 1) R₀)=0)
    (g : ℝ → ℝ) (j : Continuous g) :
    deficit L₁ α (squareCost m R₀ W₁ W₂) g=0 := by
  have h := d.local_loss
  have i := weight_cont h.data (χ:=fun _ => 1) continuous_const
  have one (f : ℝ → ℝ) (r : Continuous f) : deficit L₁ α (squareCost m R₀ W₁ W₂) f≤0 := by
    let a := ‖field (fun x => f x*R₀ x)‖
    have s := h.bound (fun x => a*weighted (fun _ => 1) R₀ x-f x)
      ((continuous_const.mul i).sub r) (by
        intro x k
        have w := (field (fun x => f x*R₀ x)).norm_coe_le_norm ⟨x,k⟩
        rw [field_eq (v:=fun x => f x*R₀ x) (r.mul h.data.root).continuousOn,Real.norm_eq_abs] at w
        rw [sub_nonneg,weighted,←mul_div_assoc,mul_one,le_div_iff₀ (h.data.pos x)]
        exact (le_abs_self _).trans w)
    have z := sub_nonneg.mpr s
    rw [←deficit,deficit_line u i r h.integrable,n,mul_zero,zero_sub,neg_nonneg] at z
    exact z
  apply le_antisymm (one _ j)
  have e := one (fun x => 0*weighted (fun _ => 1) R₀ x-g x) ((continuous_const (y:=(0:ℝ))).mul i |>.sub j)
  rw [deficit_line u i j h.integrable,zero_mul,zero_sub,neg_nonpos] at e
  exact e

theorem carry_const (u : Positive B L₁) (c m X V) :
    carry (fun _ => c) m L₁ X V=0 := by
  have a := flux_mul u (f:=fun _ => (0:ℝ)) intervalIntegrable_const 0
  simp only [zero_mul] at a
  unfold carry fine
  simp [a]

theorem Moving.unweighted (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (z : α≤B) :
    limitingRate (fun _ => 1) m L₁ X V (forcePart m α R₀ W₁) (forcePart m α R₀ W₂)=
      -(deficit L₁ α (squareCost m R₀ W₁ W₂) (weighted (fun _ => 1) R₀))/2 := by
  rw [d.rate u z contDiff_const (LipschitzWith.const _) (fun _ => rfl),carry_const u]
  simp [pair,neg_div]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.phaseFlux_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.weight_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.work_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.nonneg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.deficit_line
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.rigidity
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.carry_const
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.unweighted

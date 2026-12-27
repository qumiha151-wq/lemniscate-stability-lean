import LengthGrowth.LongChords.ForceLimits

/-! # Transport and both derivative limits at positive speed -/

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

def chordAvg (f : ℝ → ℝ) (h x : ℝ) := ∫ r in (0:ℝ)..1,f (x+h*r)

theorem chordAvg_joint (i : Continuous f) :
    Continuous (Function.uncurry (chordAvg f)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun z : ℝ × ℝ => fun r => f (z.2+z.1*r))
    (i.comp (continuous_fst.snd.add (continuous_fst.fst.mul continuous_snd))) continuous_const

theorem chordAvg_zero (f x) : chordAvg f 0 x=f x := by simp [chordAvg]

theorem chordAvg_eq (f x) (p : h≠0) : chordAvg f h x=avg h f x := by
  rw [chordAvg,intervalIntegral.integral_comp_add_mul f p x,mul_zero,add_zero,mul_one,
    smul_eq_mul,inv_mul_eq_div,avg]

theorem chordAvg_deriv (p : ∀ x,DifferentiableAt ℝ X x)
    (c : Continuous (deriv X)) (r : h≠0) (x) :
    chordAvg (deriv X) h x=secant h X x := by
  rw [chordAvg_eq _ _ r,←secant_avg c (fun y => (p y).hasDerivAt)]

def broad (κ : ℝ) (χ X V : ℝ → ℝ) (h x) :=
  χ x*tilt κ (chordAvg (deriv X) h x) (chordAvg (deriv V) h x)
    (deriv X (x+h)) (deriv V (x+h))

def plain (κ : ℝ) (χ X V : ℝ → ℝ) (h x) :=
  χ x*shell κ (chordAvg (deriv X) h x) (chordAvg (deriv V) h x)

def covered (κ : ℝ) (χ X V : ℝ → ℝ) (h x) :=
  chordAvg (broad κ χ X V h) h (x-h)-plain κ χ X V h x

theorem covered_eq (d : AxisPair X V) (κ χ) (p : 0<h) :
    covered κ χ X V h=excess κ h χ X V := by
  funext x
  rw [covered,chordAvg_eq _ _ p.ne',avg,sub_add_cancel,excess,packet,back]
  simp only [plain,broad,edge,sample,momentum,tilt,
    chordAvg_deriv d.one d.first p.ne',chordAvg_deriv d.two d.second p.ne',
    intervalIntegral.integral_div,mul_add,mul_assoc]

theorem covered_zero (κ χ X V) :
    covered κ χ X V 0=fun x => tangentWork κ χ X V x-fine κ χ X V x := by
  funext x
  simp only [covered,chordAvg_zero,broad,plain,sub_zero,add_zero,tangentWork,fine]

theorem covered_joint (d : AxisPair X V) (i : Continuous χ) (k : 0<κ) :
    Continuous (Function.uncurry (covered κ χ X V)) := by
  have f := chordAvg_joint d.first
  have g := chordAvg_joint d.second
  have r : Continuous (fun z : ℝ × ℝ => z.2+z.1) := continuous_snd.add continuous_fst
  have j : Continuous (Function.uncurry (broad κ χ X V)) :=
    (i.comp continuous_snd).mul (((sensitivity_ct k f g).mul (d.first.comp r)).add
      ((sensitivity_ct k g f).mul (d.second.comp r)))
  have l : Continuous (Function.uncurry (plain κ χ X V)) :=
    (i.comp continuous_snd).mul (shell_cont f g κ)
  have e : Continuous (fun z : ℝ × ℝ => chordAvg (broad κ χ X V z.1) z.1 (z.2-z.1)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun z : ℝ × ℝ => fun t => broad κ χ X V z.1 (z.2-z.1+z.1*t))
      (j.comp (continuous_fst.fst.prodMk ((continuous_fst.snd.sub continuous_fst.fst).add
        (continuous_fst.fst.mul continuous_snd)))) continuous_const
  exact e.sub l

end Balance
end Material
end Recovery

end

/-! ## Loss terms on regular slices, including measures with atoms -/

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

def tangentExcess (κ : ℝ) (χ X V : ℝ → ℝ) (x) :=
  tangentWork κ χ X V x-fine κ χ X V x

theorem loss_limit (d : AxisPair X V) (i : Continuous χ) (k : 0<κ) (u : Positive B L₁) :
    Tendsto (fun h => L₁ (field (excess κ h χ X V))) (𝓝[>] 0)
      (𝓝 (L₁ (field (tangentExcess κ χ X V)))) := by
  have e := (u.ct.comp (field_joint (covered_joint d i k))).tendsto 0
  simp only [Function.comp_def,covered_zero] at e
  apply (e.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [small_pos] with h j
  rw [covered_eq d _ _ j.1]

theorem Moving.away (d : Moving C K m α R₀ W₁ W₂ X V L₁) (x κ) :
    minSlope K≤shell κ (deriv X x) (deriv V x) := by
  have v {f} (p : Periodic f) : deriv f (Int.fract x)=deriv f x := by
    simpa only [Int.fract,zsmul_eq_mul,mul_one] using (deriv_loop p).sub_zsmul_eq (x:=x) ⌊x⌋
  simpa only [v d.space.left,v d.space.right] using d.floor _ (rem_mem x) κ

theorem excess_joint (d : Moving C K m α R₀ W₁ W₂ X V L₁) (i : Continuous χ) :
    Continuous (Function.uncurry (fun κ => tangentExcess κ χ X V)) := by
  have a := d.cx.comp (show Continuous (Prod.snd : ℝ × ℝ → ℝ) from continuous_snd)
  have b := d.cy.comp (show Continuous (Prod.snd : ℝ × ℝ → ℝ) from continuous_snd)
  have v : Continuous (fun z : ℝ × ℝ => shell z.1 (deriv X z.2) (deriv V z.2)) :=
    (((a.pow 2).add (b.pow 2)).add (continuous_fst.pow 2)).sqrt.sqrt
  have g {f : ℝ → ℝ} (j : Continuous f) :
      Continuous (fun z : ℝ × ℝ => f z.2/(2*shell z.1 (deriv X z.2) (deriv V z.2)^3)) :=
    (j.comp continuous_snd).div (continuous_const.mul (v.pow 3)) (fun z =>
      ne_of_gt (mul_pos (by norm_num)
        (pow_pos ((minSlope_pos d.band.pos).trans_le (d.away z.2 z.1)) _)))
  have h : Continuous (fun z : ℝ × ℝ => tangentWork z.1 χ X V z.2) := by
    simp only [tangentWork,tilt,sensitivity,flip_shell _ (deriv V _)]
    exact (i.comp continuous_snd).mul (((g d.cx).mul a).add ((g d.cy).mul b))
  exact h.sub ((i.comp continuous_snd).mul v)

theorem loss_end (d : Moving C K m α R₀ W₁ W₂ X V L₁) (i : Continuous χ) (u : Positive B L₁) :
    Tendsto (fun κ => L₁ (field (tangentExcess κ χ X V))) (𝓝[>] 0)
      (𝓝 (L₁ (field (tangentExcess 0 χ X V)))) :=
  ((u.ct.comp (field_joint (excess_joint d i))).tendsto 0).mono_left nhdsWithin_le_nhds

end Balance
end Material
end Recovery

end

/-! ## Both successive limits of the active time derivative -/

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

def movingRate (κ : ℝ) (χ : ℝ → ℝ) (m : ℝ) (L₁ : Field → ℝ) (X V R Z : ℝ → ℝ) :=
  (L₁ (field (tangentExcess κ χ X V))+L₁ 1*offset κ χ X V-
    flux L₁ (fine κ (deriv χ) X V)+m*fineWork κ χ X V R Z)/√m

def limitingRate (χ : ℝ → ℝ) (m : ℝ) (L₁ : Field → ℝ) (X V R Z : ℝ → ℝ) :=
  (L₁ (field (tangentExcess 0 χ X V))-
    flux L₁ (fine 0 (deriv χ) X V)+m*fineWork 0 χ X V R Z)/√m

theorem moving_limit (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (z : 0≤B)
    (k : 0<κ) {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ)
    (a : Phase.Sq 1 R) (b : Phase.Sq 1 Z) :
    Tendsto (fun h => chordRate κ h χ m L₁ X V R Z) (𝓝[>] 0)
      (𝓝 (movingRate κ χ m L₁ X V R Z)) := by
  have c := loss_limit d.axes j.continuous k u
  have v := (mean_limit d.space j.continuous l k).const_mul (L₁ 1)
  have f := edge_flux d.space (j.continuous_deriv le_rfl) (deriv_loop l) κ u z
  have e := (exertion_limit d.axes k j i l a b).const_mul m
  apply ((((c.add v).sub f).add e).div_const (√m)).congr'
  apply Eventually.of_forall
  intro h
  rw [div_eq_iff (Real.sqrt_pos.mpr d.band.mpos).ne',mul_comm (chordRate _ _ _ _ _ _ _ _ _),
    split_rate u k j l d.space.one d.space.two d.space.left d.space.right d.band.mpos]

theorem moving_end (d : Moving C K m α R₀ W₁ W₂ X V L₁) (u : Positive B L₁) (z : 0≤B)
    {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ)
    (a : Phase.Sq 1 R) (b : Phase.Sq 1 Z) :
    Tendsto (fun κ => movingRate κ χ m L₁ X V R Z) (𝓝[>] 0)
      (𝓝 (limitingRate χ m L₁ X V R Z)) := by
  have c := loss_end d j.continuous u
  have v := (offset_zero d.space j.continuous l).const_mul (L₁ 1)
  have f := fine_flux d.space (j.continuous_deriv le_rfl) (deriv_loop l) u z
  have e := (fineWork_limit d j i l a b).const_mul m
  simpa only [mul_zero,add_zero] using! ((((c.add v).sub f).add e).div_const (√m))

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chordAvg_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chordAvg_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chordAvg_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chordAvg_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.covered_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.covered_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.covered_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.loss_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.away
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.excess_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.loss_end
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.moving_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.moving_end

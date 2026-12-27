import LengthGrowth.LongChords.PhaseConservation

/-! # The mean drift of the phase potential -/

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

theorem ac_of_square (i : AbsolutelyContinuousOnInterval (fun x => f x^2) 0 1)
    (e : 0<ε) (p : ∀ x,ε≤f x) :
    AbsolutelyContinuousOnInterval f 0 1 := by
  apply Phase.Time.ac_of_control (i.const_mul ε⁻¹)
  intro x y
  have a := e.trans_le (p x)
  have b := e.trans_le (p y)
  rw [Real.dist_eq,Real.dist_eq,←mul_sub,sq_sub_sq,abs_mul,abs_mul,
    abs_of_pos (inv_pos.mpr e),abs_of_pos (add_pos a b),←mul_assoc,←mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  rw [mul_assoc,inv_mul_eq_div]
  have h : 1≤(f x+f y)/ε := by rw [le_div_iff₀ e,one_mul];exact (p x).trans (le_add_of_nonneg_right b.le)
  linarith

theorem Moving.root_ac (d : Moving C K m α R₀ W₁ W₂ X V L₁) :
    AbsolutelyContinuousOnInterval R₀ 0 1 := by
  have q := d.local_loss
  have c := d.band.pos
  have e (x) := (d.band.range x).1
  apply ac_of_square _ (Real.sqrt_pos.mpr (one_div_pos.mpr c))
    (fun x => Real.sqrt_le_iff.mpr ⟨(q.data.pos x).le,e x⟩)
  apply ac_of_square (f:=fun x => R₀ x^2) _ (one_div_pos.mpr c) e
  have e₁ (x) : (R₀ x^2)^2=W₁ x^2+W₂ x^2 := by
    rw [←pow_mul,show 2*2=4 by decide,stress_norm q.root_eq]
  simp only [e₁]
  simp only [pow_two]
  exact (q.first.1.mul q.first.1).add (q.second.1.mul q.second.1)

theorem Moving.primitive_flux (d : Moving C K m α R₀ W₁ W₂ X V L₁) :
    phaseFlux R₀ W₁ W₂ (forcePart m α R₀ W₁) (forcePart m α R₀ W₂) =ᵐ[clockVol]
      fun x => (-3*α*mean/(5*m))*deriv (fun y => R₀ y^5) x := by
  have q := d.local_loss
  filter_upwards [on_clock,ae_restrict_of_ae q.first.1.ae_differentiableAt,
    ae_restrict_of_ae q.second.1.ae_differentiableAt] with x i a b
  have z := Icc_subset_uIcc i
  have h : deriv (fun y => R₀ y^5) x=_ := ((d.radial (a z) (b z)).pow 5).deriv
  have l := q.data.pos x
  have r := q.data.mass
  have w := cycle.mean_pos
  rw [h]
  simp only [phaseFlux,forcePart,response,density,radialSlope,one_div,inv_div,
    Nat.cast_ofNat,show 5-1=4 by decide]
  field_simp
  ring

theorem Moving.zero_flux (d : Moving C K m α R₀ W₁ W₂ X V L₁) (l : R₀ 0=R₀ 1) :
    total (phaseFlux R₀ W₁ W₂ (forcePart m α R₀ W₁) (forcePart m α R₀ W₂))=0 := by
  rw [integral_one,integral_congr_ae d.primitive_flux,integral_const_mul,←integral_one,
    total,(Phase.ac_pow d.root_ac 5).integral_deriv_eq_sub,l,sub_self,mul_zero]

theorem current_total (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,total (current m₁ τ Y₁ Y₂ t)=0 := by
  filter_upwards [regular_slices v₁ d,current_stop v₁,v₁.clock.supported,on_clock] with t e f h j
  by_cases p : 0<deriv τ t
  · exact (e p).zero_flux (stress_seam v₁ j (h p)).2.2
  rw [f p]
  exact total_const 0

end Balance
end Material
end Recovery

end

/-! ## Integrability of the translation speed of the phase potential -/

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

theorem drift_int (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : Continuous φ) (l : Periodic φ) :
    Integrable (fun t => flux (ν t) (fine 0 φ (lift Y₁ t) (lift Y₂ t))/√(m₁ t)) clockVol := by
  have r := route v₁ d
  have b := (ps 0).span_pos.le.trans (ps 0).span_up
  have q : AEMeasurable (fun t => flux (ν t) (fine 0 φ (lift Y₁ t) (lift Y₂ t))) clockVol :=
    aemeasurable_of_tendsto_metrizable_ae (𝓝[>] 0)
      (fun h => joint_flux d (joint_edge r.one.motion r.two.motion i 0 h))
      (Eventually.of_forall fun t => edge_flux (r.slice t) i l 0 (d.positive t) b)
  have z : AEMeasurable m₁ clockVol :=
    ((mass_ct v₁).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  apply (integrable_const (4*(T+M^2)*(‖field φ‖*roof C 0)*√(bound c M))).mono'
    (q.div (Real.continuous_sqrt.measurable.comp_aemeasurable z)).aestronglyMeasurable
  filter_upwards [r.one.rows] with t h
  rw [Real.norm_eq_abs]
  have e := fine_bound (r.slice t) i l 0
  exact over_root h.mass h.inverse (flux_size h.pos b (bounded_int (fine_meas i _ _ _) e) e)

theorem mean_int (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    IntervalIntegrable (weightedRate (fun _ => 1) m₁ τ ν Y₁ Y₂) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply (drift_int v₁ d (φ:=fun _ => 1) continuous_const (fun _ => rfl)).congr
  filter_upwards [current_total v₁ d] with t e
  have a : pair (fun _ => 1) (current m₁ τ Y₁ Y₂ t)=0 := by
    simpa only [pair,one_mul,total] using e
  rw [weightedRate,a,add_zero]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ac_of_square
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.root_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.primitive_flux
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.zero_flux
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.current_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.drift_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.mean_int

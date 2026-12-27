import LengthGrowth.LongChords.ActiveTangents

/-! # Cost of the inverted stress on active slices -/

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

variable {x₁ x₂ y₁ y₂ : ℝ}

theorem Moving.ac (d : Moving C K m α R₀ W₁ W₂ X V L₁) :
    AbsolutelyContinuousOnInterval (deriv X) 0 1 ∧ AbsolutelyContinuousOnInterval (deriv V) 0 1 := by
  have l := d.local_loss
  have r := tangent_ac l.first l.second d.band l.root_eq
  exact ⟨base_congr (r _ l.first) d.dx.symm,base_congr (r _ l.second) d.dy.symm⟩

theorem Moving.nr (d : Moving C K m α R₀ W₁ W₂ X V L₁) (x) :
    N (W₁ x) (W₂ x)=R₀ x^4 := (stress_norm d.local_loss.root_eq x).symm

theorem Moving.unpack (d : Moving C K m α R₀ W₁ W₂ X V L₁) (j : x∈Icc 0 1) :
    deriv X x=m*invX (W₁ x) (W₂ x) ∧ deriv V x=m*invY (W₁ x) (W₂ x) := by
  rw [d.dx j,d.dy j,tangent,tangent,invX,invY,d.nr]
  simp only [mul_div_assoc,and_self]

theorem Moving.lower (d : Moving C K m α R₀ W₁ W₂ X V L₁) (x) :
    (1/K)^2≤N (W₁ x) (W₂ x) := by
  have p := d.band.pos
  rw [d.nr,show 4=2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (d.band.range x).1 2

theorem Moving.length (d : Moving C K m α R₀ W₁ W₂ X V L₁) (j : x∈Icc 0 1) :
    deriv X x^2+deriv V x^2=(m/R₀ x^2)^2 := by
  have p := d.local_loss.data.pos x
  have i : 0<N (W₁ x) (W₂ x) := (d.nr x).symm ▸ pow_pos p 4
  rw [(d.unpack j).1,(d.unpack j).2,mul_pow,mul_pow,←mul_add,
    ←show N (invX (W₁ x) (W₂ x)) (invY (W₁ x) (W₂ x))=(invX (W₁ x) (W₂ x))^2+(invY (W₁ x) (W₂ x))^2 from rfl]
  rw [inv_radius i,d.nr,mul_one_div,div_pow,←pow_mul]

def inverseCost (K : ℝ) := 2*K^2/((1/K)^2*(1/K)^2)

theorem Moving.difference (d : Moving C K m α R₀ W₁ W₂ X V L₁)
    (i : x∈Icc 0 1) (j : y∈Icc 0 1) :
    Planar.diff (deriv X x) (deriv V x) (deriv X y) (deriv V y)≤
    inverseCost K*Planar.diff (W₁ x) (W₂ x) (W₁ y) (W₂ y) := by
  have p := d.band.pos
  have e : |m|≤K := by rw [abs_of_pos d.band.mpos]; exact d.band.mass.2
  rw [(d.unpack i).1,(d.unpack i).2,(d.unpack j).1,(d.unpack j).2]
  simpa only [inverseCost,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using
    inv_bound (by positivity) (d.lower x) (d.lower y) e m

end Balance
end Material
end Recovery

end

/-! ## The square-integrable spatial derivative is paid by the loss -/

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

variable {x₁ x₂ y₁ y₂ : ℝ}

theorem Moving.boundDX (d : Moving C K m α R₀ W₁ W₂ X V L₁) :
    ∀ᵐ x ∂clockVol,diffSq (deriv X) (deriv V) x≤ inverseCost K*diffSq W₁ W₂ x := by
  have l := d.local_loss
  filter_upwards [interior_ae,ae_restrict_of_ae d.ac.1.ae_differentiableAt,
    ae_restrict_of_ae d.ac.2.ae_differentiableAt,ae_restrict_of_ae l.first.1.ae_differentiableAt,
    ae_restrict_of_ae l.second.1.ae_differentiableAt] with x a b c e f
  have j := Ioo_subset_Icc_self a
  have u := Icc_subset_uIcc j
  have i := ((secant_limit (b u)).pow 2).add ((secant_limit (c u)).pow 2)
  have v := (((secant_limit (e u)).pow 2).add ((secant_limit (f u)).pow 2)).const_mul (inverseCost K)
  apply le_of_tendsto_of_tendsto i v
  have y : Tendsto (fun h => x+h) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have h : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_add x
  filter_upwards [y.eventually (Icc_mem_nhds a.1 a.2)] with h k
  have t := div_le_div_of_nonneg_right (d.difference k j) (sq_nonneg h)
  simp only [secant,div_pow,←add_div,←mul_div_assoc]
  exact t

theorem Moving.sq (d : Moving C K m α R₀ W₁ W₂ X V L₁) :
    Phase.AC2 1 (deriv X) ∧ Phase.AC2 1 (deriv V) := by
  have l := d.local_loss
  have a : IntervalIntegrable (fun x => inverseCost K*diffSq W₁ W₂ x) volume 0 1 :=
    (l.first.2.add l.second.2).const_mul _
  have u : uIoc (0:ℝ) 1=Ioc 0 1 := uIoc_of_le zero_le_one
  refine ⟨⟨d.ac.1,a.mono_fun' ((measurable_deriv _).pow_const 2).aestronglyMeasurable ?_⟩,
    ⟨d.ac.2,a.mono_fun' ((measurable_deriv _).pow_const 2).aestronglyMeasurable ?_⟩⟩
  · rw [u]
    filter_upwards [d.boundDX] with x k
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans k
  rw [u]
  filter_upwards [d.boundDX] with x k
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans k

theorem Moving.paid (d : Moving C K m α R₀ W₁ W₂ X V L₁)
    (u : Positive B L₁) :
    α*total (diffSq (deriv X) (deriv V))≤ inverseCost K*driftPrice K B := by
  have z := d.local_loss
  have a := gradient_price z u d.band
  have g : total (diffSq (deriv X) (deriv V))≤total (fun x => inverseCost K*diffSq W₁ W₂ x) := by
    rw [total,total,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply integral_mono_ae _ _ d.boundDX
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (d.sq.1.2.add d.sq.2.2)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((z.first.2.add z.second.2).const_mul _)
  rw [total_scale] at g
  apply (mul_le_mul_of_nonneg_left g z.speed.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (by unfold inverseCost; positivity)

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.nr
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.unpack
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.lower
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.length
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.difference
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.boundDX
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.paid

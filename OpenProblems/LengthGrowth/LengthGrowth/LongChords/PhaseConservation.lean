import LengthGrowth.LongChords.InteriorDeficit

/-! # The local phase conservation law on every interior interval -/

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

def densityAt (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t x) :=
  √(m₁ t)*shell 0 (deriv (lift Y₁ t) x) (deriv (lift Y₂ t) x)

theorem density_pair (m₁ Y₁ Y₂ χ t) :
    pair χ (densityAt m₁ Y₁ Y₂ t)=phaseAt χ m₁ (lift Y₁) (lift Y₂) 0 t := by
  rw [phaseAt,total,←intervalIntegral.integral_const_mul,pair]
  apply intervalIntegral.integral_congr
  exact fun _ _ => mul_left_comm _ _ _

theorem density_total (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (j : s∈inside T τ) : total (densityAt m₁ Y₁ Y₂ s)=P := by
  have e := density_pair m₁ Y₁ Y₂ (fun _ => 1) s
  rw [phase_read v₁ j.1,interior_phase v₁ d j.1 j.2] at e
  simpa only [pair,one_mul,total] using e

theorem density_sq (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) (t) :
    Phase.Sq 1 (densityAt m₁ Y₁ Y₂ t) := by
  have g := (route v₁ d).slice t
  have i : Measurable (densityAt m₁ Y₁ Y₂ t) :=
    measurable_const.mul (by unfold shell;fun_prop)
  have b (x) : |densityAt m₁ Y₁ Y₂ t x|≤√(m₁ t)*roof C 0 := by
    rw [densityAt,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (shell_nonneg _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply shell_cap
    · simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (c_nonneg v₁.one)] using
        norm_deriv_le_of_lipschitz (x₀:=x) g.one
    simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (c_nonneg v₁.one)] using
      norm_deriv_le_of_lipschitz (x₀:=x) g.two
  refine ⟨bounded_int i b,bounded_int (i.pow_const 2) (K:=(√(m₁ t)*roof C 0)^2) ?_⟩
  intro x
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (b x) _

theorem phase_le (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ) (n : ∀ x,0≤χ x)
    (i : a∈inside T τ) (o : b∈inside T τ) (k : a≤b) :
    IntegrableOn (weightedRate (deriv χ) m₁ τ ν Y₁ Y₂) (Ioc a b) clockVol ∧
    pair χ (densityAt m₁ Y₁ Y₂ b)-pair χ (densityAt m₁ Y₁ Y₂ a)≤
      -(∫ t in Ioc a b,weightedRate (deriv χ) m₁ τ ν Y₁ Y₂ t ∂clockVol) := by
  obtain ⟨z,y⟩ := (route v₁ d).integrated j l n
  have e : driftRate χ m₁ τ ν Y₁ Y₂ =ᵐ[clockVol.restrict (Ioc a b)]
      fun t => -weightedRate (deriv χ) m₁ τ ν Y₁ Y₂ t := by
    filter_upwards [ae_restrict_of_ae (interior_rate v₁ d j l),
      ae_restrict_mem measurableSet_Ioc] with t p s
    exact p (inside_between v₁.clock.scale i o (Ioc_subset_Icc_self s))
  have u : Integrable (driftRate χ m₁ τ ν Y₁ Y₂) clockVol := z
  have f := (u.restrict (s:=Ioc a b)).congr e
  refine ⟨?_,?_⟩
  · simpa only [Pi.neg_def,neg_neg,IntegrableOn] using f.neg
  rw [density_pair,density_pair,←integral_neg,←integral_congr_ae e]
  exact y a b i.1.1 o.1.2 k

end Balance
end Material
end Recovery

end

/-! ## Localization by complementary nonnegative weights -/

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

theorem density_shift (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (j : Continuous χ) (i : t∈inside T τ) (L) :
    pair (fun x => L+χ x) (densityAt m₁ Y₁ Y₂ t)=L*P+pair χ (densityAt m₁ Y₁ Y₂ t) := by
  have f := (density_sq v₁ d t).1
  rw [←density_total v₁ d i]
  unfold pair total
  simp only [add_mul]
  rw [intervalIntegral.integral_add (f.const_mul _) (f.continuousOn_mul j.continuousOn),
    intervalIntegral.integral_const_mul]

theorem upper_phase (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ)
    (i : a∈inside T τ) (o : b∈inside T τ) (k : a≤b) :
    IntegrableOn (weightedRate (deriv χ) m₁ τ ν Y₁ Y₂) (Ioc a b) clockVol ∧
    pair χ (densityAt m₁ Y₁ Y₂ b)-pair χ (densityAt m₁ Y₁ Y₂ a)≤
      -(∫ t in Ioc a b,weightedRate (deriv χ) m₁ τ ν Y₁ Y₂ t ∂clockVol) := by
  let L := ‖field χ‖
  have e (x) : 0≤L+χ x := neg_le_iff_add_nonneg'.mp (neg_le_of_abs_le (periodic_size j.continuous l x))
  have f := phase_le v₁ d (χ:=fun x => L+χ x) (contDiff_const.add j)
    (fun x => congrArg (L+·) (l x)) e i o k
  have y : deriv (fun x => L+χ x)=deriv χ := by funext x;simp
  rwa [y,density_shift v₁ d j.continuous o,density_shift v₁ d j.continuous i,
    add_sub_add_left_eq_sub] at f

theorem rate_neg (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : Continuous φ) (l : Periodic φ) (t) :
    weightedRate (fun x => -φ x) m₁ τ ν Y₁ Y₂ t= -weightedRate φ m₁ τ ν Y₁ Y₂ t := by
  have u := flux_mul (d.positive t) (bounded_int (fine_meas i _ _ _)
    (fine_bound ((route v₁ d).slice t) i l 0)) (-1)
  have e : fine 0 (fun x => -φ x) (lift Y₁ t) (lift Y₂ t)=
      fun x => -1*fine 0 φ (lift Y₁ t) (lift Y₂ t) x := by
    funext x
    simp [fine]
  rw [weightedRate,weightedRate,e,u]
  simp [pair,neg_mul,intervalIntegral.integral_neg,neg_div,add_comm]

theorem conservation (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (j : ContDiff ℝ 1 χ) (l : Periodic χ)
    (i : a∈inside T τ) (o : b∈inside T τ) (k : a≤b) :
    IntervalIntegrable (weightedRate (deriv χ) m₁ τ ν Y₁ Y₂) volume a b ∧
    pair χ (densityAt m₁ Y₁ Y₂ b)-pair χ (densityAt m₁ Y₁ Y₂ a)=
      -(∫ t in a..b,weightedRate (deriv χ) m₁ τ ν Y₁ Y₂ t) := by
  obtain ⟨r,h⟩ := upper_phase v₁ d j l i o k
  have m := (upper_phase v₁ d (χ:=fun x => -χ x) j.neg (fun x => congrArg Neg.neg (l x)) i o k).2
  have z : deriv (fun x => -χ x)=fun x => -deriv χ x := by funext x;simp
  rw [z] at m
  simp only [rate_neg v₁ d (j.continuous_deriv le_rfl) (deriv_loop l),
    integral_neg,neg_neg] at m
  rw [IntegrableOn,clock_on i.1.1 o.1.2] at r
  rw [clock_on i.1.1 o.1.2] at h m
  rw [intervalIntegral.integral_of_le k,intervalIntegrable_iff_integrableOn_Ioc_of_le k]
  refine ⟨r,le_antisymm h ?_⟩
  simp only [pair,neg_mul,intervalIntegral.integral_neg] at m ⊢
  linarith only [m]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.density_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.density_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.density_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.phase_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.density_shift
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.upper_phase
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rate_neg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.conservation

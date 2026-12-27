import LengthGrowth.LongChords.PhaseMonotonicity

/-! # The macroscopic phase theorem from an annular sequence -/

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

def phaseRead (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  Material.functional (m₁ s) (grad Y₁ s) (grad Y₂ s)

def driftRate (χ m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  fullRate χ m₁ τ ν (lift Y₁) (lift Y₂) (forceAt m₁ τ Y₁ Y₂ (limit1 m₁ Y₁ Y₂))
    (forceAt m₁ τ Y₁ Y₂ (limit2 m₁ Y₁ Y₂))

theorem phase_read (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : s∈Icc 0 1) :
    phaseAt (fun _ => 1) m₁ (lift Y₁) (lift Y₂) 0 s=phaseRead m₁ Y₁ Y₂ s := by
  rw [phaseAt,phaseRead,Material.functional,total,total,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one]
  filter_upwards [slope_eq v₁.one i,slope_eq v₁.two i] with x a b
  simp only [fine,shell,a,b,Planar.rad,Phase.Time.radius,Real.sqrt_mul (mass_limit_pos v₁ i).le,
    zero_pow (by decide : (2:ℕ)≠0),add_zero,one_mul]

theorem drift_sign (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    driftRate (fun _ => 1) m₁ τ ν Y₁ Y₂ ≤ᵐ[clockVol] 0 := by
  filter_upwards [regular_slices v₁ d,v₁.clock.speed_range] with t u v
  change driftRate _ _ _ _ _ _ t≤0
  unfold driftRate fullRate forceAt
  split
  next e =>
    have r := u e
    rw [r.unweighted (d.positive t) v.2]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (r.nonneg continuous_const (fun _ _ => zero_le_one))) two_pos.le
  rw [carry_const (d.positive t)]

theorem phase_inequality (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    Integrable (driftRate (fun _ => 1) m₁ τ ν Y₁ Y₂) clockVol ∧
    ∀ a b,0≤a → b≤1 → a≤b →
      phaseRead m₁ Y₁ Y₂ b-phaseRead m₁ Y₁ Y₂ a≤
        ∫ t in Ioc a b,driftRate (fun _ => 1) m₁ τ ν Y₁ Y₂ t ∂clockVol := by
  obtain ⟨i,q⟩ := (route v₁ d).integrated (χ:=fun _ => 1) contDiff_const (fun _ => rfl)
    (fun _ => zero_le_one)
  refine ⟨i,?_⟩
  intro a b u v h
  rw [←phase_read v₁ ⟨u.trans h,v⟩,←phase_read v₁ ⟨u,h.trans v⟩]
  exact q a b u v h

theorem antitone (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    AntitoneOn (phaseRead m₁ Y₁ Y₂) (Icc 0 1) := by
  intro a i b j l
  exact sub_nonpos.mp (((phase_inequality v₁ d).2 a b i.1 j.2 l).trans
    (integral_nonpos_of_ae (ae_restrict_of_ae (drift_sign v₁ d))))

theorem interior_phase (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : s∈Icc 0 1) (j : τ s∈Ioo 0 T) : phaseRead m₁ Y₁ Y₂ s=P := by
  have h : Phase.Transport.Moving τ {t | phaseRead m₁ Y₁ Y₂ t=P} := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp v₁.phase_ae] with t e
    exact fun r => e (Ioo_subset_Ioc_self r)
  exact v₁.clock.scale.pin h (antitone v₁ d) (fun _ m _ => m) i j

end Balance
end Material
end Recovery

end

/-! ## Macroscopic phase from the original sequence and at bounded-loss times -/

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

theorem recovered_phase (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : s∈Icc 0 1)
    (p : ∀ x,0<limitRoot m₁ Y₁ Y₂ s x) :
    phaseRead m₁ Y₁ Y₂ s=m₁ s*total (fun x => 1/limitRoot m₁ Y₁ Y₂ s x) := by
  rw [phaseRead,Material.functional,total,total,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x h
  rw [uIcc_of_le zero_le_one] at h
  have y := p x
  have z := mass_limit_pos v₁ i
  obtain ⟨a,b⟩ := stress_tangent y h
  have u : grad Y₁ s x^2+grad Y₂ s x^2=(m₁ s/limitRoot m₁ Y₁ Y₂ s x^2)^2 := by
    have e : limitRoot m₁ Y₁ Y₂ s x^4=limit1 m₁ Y₁ Y₂ s x^2+limit2 m₁ Y₁ Y₂ s x^2 :=
      stress_norm (R₀:=limitRoot m₁ Y₁ Y₂ s) rfl x
    rw [a,b,tangent,tangent]
    field_simp
    linear_combination -e
  simp only [Planar.rad,Phase.Time.radius]
  rw [u,Real.sqrt_sq (by positivity),mul_one_div,
    show m₁ s*(m₁ s/limitRoot m₁ Y₁ Y₂ s x^2)=(m₁ s/limitRoot m₁ Y₁ Y₂ s x)^2 by
      rw [div_pow,←mul_div_assoc,pow_two (m₁ s)],Real.sqrt_sq (by positivity)]

def readSize (u₁ : Batch ps c C) (r₁ : ℕ → ℝ) (k : ∀ n,r₁ n∈Icc 0 1) (n) :=
  (u₁.tracks n).size ⟨(ps n).phys (r₁ n),(ps n).within (k n)⟩

theorem bounded_slices (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) {r₁ : ℕ → ℝ}
    (i : s∈Icc 0 1) (k : ∀ n,r₁ n∈Icc 0 1) (l : Tendsto r₁ atTop (𝓝 s))
    (d : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D) :
    Tendsto (fun n => mean*readSize u₁ r₁ k n) atTop (𝓝 (phaseRead m₁ Y₁ Y₂ s)) ∧
    phaseRead m₁ Y₁ Y₂ s=m₁ s*total (fun x => 1/limitRoot m₁ Y₁ Y₂ s x) ∧
    phaseRead m₁ Y₁ Y₂ s=P := by
  exact ⟨endpoint_phase u₁.high (u₁.co first) (u₁.co second) u₁.enough k d v₁.one v₁.two i l
    v₁.clock (fun n => at_clock (u₁.smooth n) (u₁.annulus n) (u₁.small n)
      u₁.rotor u₁.upper u₁.inverse (k n)),
    recovered_phase v₁ i (v₁.paired i k l d).sample.positive,v₁.moving i k l d⟩

theorem macroscopic_phase (a : ∀ n,SmoothStart (ps n)) (b : ∀ n,Annular (ps n) c)
    (h : Tendsto k₁ atTop atTop) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ C,
      ∃ u₁ : Batch (k₁:=k₁ ∘ j) (fun n => ps (j n)) c C,∃ P τ m₁ Y₁ Y₂ ν,
        Profile u₁ P τ m₁ Y₁ Y₂ ∧ Distribution u₁ τ m₁ ν ∧
        AntitoneOn (phaseRead m₁ Y₁ Y₂) (Icc 0 1) ∧
        (∀ s∈Icc (0:ℝ) 1,τ s∈Ioo 0 T → phaseRead m₁ Y₁ Y₂ s=P) ∧
        (∀ᵐ s ∂clockVol,0<deriv τ s →
          phaseRead m₁ Y₁ Y₂ s=m₁ s*total (fun x => 1/limitRoot m₁ Y₁ Y₂ s x)) := by
  obtain ⟨i,g,C,u,P,τ,m,Y,V,v⟩ := Geometry.select a b h
  obtain ⟨j,f,ν,d⟩ := distribution v
  have r := v.subsequence f.tendsto_atTop
  refine ⟨i ∘ j,g.comp f,C,_,P,τ,m,Y,V,ν,r,d,antitone r d,fun _ => interior_phase r d,?_⟩
  filter_upwards [regular_slices r d,on_clock] with s q t
  exact fun e => recovered_phase r t (q e).local_loss.data.pos

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.phase_read
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.drift_sign
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.phase_inequality
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.antitone
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.interior_phase
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.recovered_phase
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bounded_slices
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.macroscopic_phase

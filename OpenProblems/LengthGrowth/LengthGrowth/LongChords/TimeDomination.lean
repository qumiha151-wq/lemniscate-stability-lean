import LengthGrowth.LongChords.PhaseDeficit

/-! # Integration through the selected scales -/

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

theorem step_right : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨step_limit.mono_right nhdsWithin_le_nhds,
    Eventually.of_forall fun n => step_pos n⟩

theorem step_le (n) : step n≤1 := by
  rw [step,div_le_iff₀ (by positivity),one_mul]
  simp

structure Dominated (K : ℝ) (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  meas : ∀ h,0<h → AEMeasurable (F h) clockVol
  bound : ∀ᵐ t ∂clockVol,∀ h∈Ioc (0:ℝ) 1,|F h t|≤K
  limit : ∀ᵐ t ∂clockVol,Tendsto (fun h => F h t) (𝓝[>] 0) (𝓝 (f t))

theorem Dominated.each (d : Dominated K F f) (i : h∈Ioc (0:ℝ) 1) :
    Integrable (F h) clockVol := by
  apply (integrable_const K).mono' (d.meas h i.1).aestronglyMeasurable
  filter_upwards [d.bound] with t e
  rw [Real.norm_eq_abs]
  exact e h i

theorem Dominated.last (d : Dominated K F f) : Integrable f clockVol := by
  have q := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (d.meas _ (step_pos n)).aestronglyMeasurable)
    (d.limit.mono fun _ t => t.comp step_right)
  apply (integrable_const K).mono' q
  filter_upwards [d.bound,d.limit] with t b i
  exact le_of_tendsto i.norm (small_pos.mono fun h k => (Real.norm_eq_abs _).trans_le (b h k))

theorem Dominated.integral (d : Dominated K F f) (S : Set ℝ) :
    Tendsto (fun h => ∫ t in S,F h t ∂clockVol) (𝓝[>] 0) (𝓝 (∫ t in S,f t ∂clockVol)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    (small_pos.mono fun h e => ((d.meas h e.1).restrict).aestronglyMeasurable) _
    (integrable_const _) (ae_restrict_of_ae d.limit)
  filter_upwards [small_pos] with h e
  exact ae_restrict_of_ae (d.bound.mono fun t b => (Real.norm_eq_abs _).trans_le (b h e))

theorem clock_on (i : 0≤a) (j : b≤1) :
    clockVol.restrict (Ioc a b)=volume.restrict (Ioc a b) :=
  Measure.restrict_restrict_of_subset (Ioc_subset_Ioc i j)

theorem clock_ftc (q : AbsolutelyContinuousOnInterval f 0 1) (i : 0≤a) (j : b≤1) (l : a≤b) :
    (∫ t in Ioc a b,deriv f t ∂clockVol)=f b-f a := by
  have h : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le l,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc i j
  rw [clock_on i j,←intervalIntegral.integral_of_le l,(q.mono h).integral_deriv_eq_sub]

end Balance
end Material
end Recovery

end

/-! ## Integrated chord estimate using vanishing scales -/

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

theorem Scales.estimate {H : ℝ → ℝ → ℝ} (e : Scales clockVol D H)
    (d : Dominated K F f)
    (p : ∀ h,0<h → AbsolutelyContinuousOnInterval (G h) 0 1)
    (m : ∀ h,0<h → ∀ᵐ t ∂clockVol,deriv (G h) t-h*timeslope H h t≤F h t)
    (z : ∀ t∈Icc (0:ℝ) 1,Tendsto (fun h => G h t) (𝓝[>] 0) (𝓝 (g t)))
    (i : 0≤a) (j : b≤1) (l : a≤b) :
    g b-g a≤∫ t in Ioc a b,f t ∂clockVol := by
  let S := Ioc a b
  have u := e.restrict S
  obtain ⟨v,r,y⟩ := u.choose
  have x := ((z b ⟨i.trans l,j⟩).sub (z a ⟨i,l.trans j⟩)).comp r
  have w := ((d.integral S).comp r).add (step_limit.mono_right nhdsWithin_le_nhds)
  rw [add_zero] at w
  apply le_of_tendsto_of_tendsto' x w
  intro n
  obtain ⟨⟨k,o⟩,c⟩ := y n
  have q := p (v n) k
  have t := ((u.speed k).1.const_mul (v n))
  have s : Integrable (deriv (G (v n))) (clockVol.restrict S) :=
    Integrable.restrict (μ:=clockVol) q.intervalIntegrable_deriv.1
  have b₁ := integral_mono_ae (s.sub t) ((d.each ⟨k,o.le.trans (step_le n)⟩).restrict (s:=S))
    (ae_restrict_of_ae (m (v n) k))
  simp only [Pi.sub_apply,S] at b₁
  rw [integral_sub s t,clock_ftc q i j l] at b₁
  exact (sub_le_iff_le_add.mp b₁).trans (add_le_add le_rfl c)

theorem Dominated.finish (d : Dominated K F f)
    (m : ∀ h,0<h → G h b-G h a≤∫ t in Ioc a b,F h t ∂clockVol)
    (u : Tendsto (fun h => G h a) (𝓝[>] 0) (𝓝 (g a)))
    (v : Tendsto (fun h => G h b) (𝓝[>] 0) (𝓝 (g b))) :
    g b-g a≤∫ t in Ioc a b,f t ∂clockVol :=
  le_of_tendsto_of_tendsto (v.sub u) (d.integral _) (small_pos.mono fun h i => m h i.1)

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Dominated.each
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Dominated.last
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Dominated.integral
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.clock_ftc
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Scales.estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Dominated.finish

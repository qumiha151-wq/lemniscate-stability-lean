import LengthGrowth.LongChords.ClockPassage

/-! # Local lower bound and time marginal of the limiting loss -/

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

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

open Oscillation.Rotor Planar Average
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
variable {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {r₁ : ℕ → ℝ}

def clip (K r : ℝ) := max 0 (min K r)
theorem clip_ct (K) : Continuous (clip K) := by unfold clip;fun_prop
theorem clip_size (h : 0≤K) (r) : dist (clip K r) 0≤K := by
  rw [Real.dist_eq,sub_zero,clip,abs_of_nonneg (le_max_left _ _)]
  exact max_le h (min_le_left _ _)

theorem loss_pos (u₁ : Batch ps c C) (p : ∀ x∈Icc 0 1,0≤q x) (n t) :
    0≤lossTest u₁ q n t := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x i
  exact mul_nonneg (p x i) (mul_nonneg ((movingFrame u₁ first n t).pg' x).le (sq_nonneg _))

theorem Profile.clipped (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (j : ContDiff ℝ 1 q)
    (h : 0≤K) :
    Integrable (fun t => clip K (workLimit m₁ Y₁ Y₂ f g q t)*deriv τ t) clockVol ∧
    ∀ S : Set ℝ,MeasurableSet S →
      Tendsto (fun n => ∫ t in S,clip K (workTest u₁ f g q n t)*weights ps n t ∂clockVol)
        atTop (𝓝 (∫ t in S,clip K (workLimit m₁ Y₁ Y₂ f g q t)*deriv τ t ∂clockVol)) := by
  apply v₁.clock.pass (Z₀:=fun n t => clip K (workTest u₁ f g q n t))
    (V₀:=fun t => clip K (workLimit m₁ Y₁ Y₂ f g q t)) (C:=K) _
    (fun n => (clip_ct _).comp (workTest_ct u₁ a.continuous b.continuous j.continuous n))
  refine ⟨fun n t => (ps n).speed_bounds (trim t),fun _ _ => clip_size h _,?_⟩
  intro t r d k o l
  have u := (v₁.subsequence o).work a b j (r₁:=fun _ => t)
    tendsto_const_nhds (fun n => (ps (k n)).loss_bound d (l n))
  exact ((clip_ct K).tendsto _).comp u

def expenditure (u₁ : Batch ps c C) (q : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  lossTest u₁ q n t*weights ps n t

theorem expenditure_ct (u₁ : Batch ps c C) (j : Continuous q) (n) :
    Continuous (expenditure u₁ q n) :=
  (lossTest_ct u₁ j n).mul (weights_ct ps n)

theorem Profile.local_bound (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (j : ContDiff ℝ 1 q)
    (p : ∀ x∈Icc 0 1,0≤q x) (h : 0≤K)
    {S : Set ℝ} (m : MeasurableSet S)
    (u : Tendsto (fun n => ∫ t in S,expenditure u₁ q n t ∂clockVol) atTop (𝓝 D)) :
    (∫ t in S,clip K (workLimit m₁ Y₁ Y₂ f g q t)*deriv τ t ∂clockVol)≤D := by
  apply le_of_tendsto_of_tendsto ((v₁.clipped a b j h).2 S m) u
  refine Eventually.of_forall fun n => ?_
  have i : Continuous (fun t => clip K (workTest u₁ f g q n t)*weights ps n t) :=
    ((clip_ct K).comp (workTest_ct u₁ a.continuous b.continuous j.continuous n)).mul
      (weights_ct ps n)
  have r := expenditure_ct u₁ j.continuous n
  apply integral_mono (i.intervalIntegrable 0 1 (μ:=volume)).1.integrableOn
    (r.intervalIntegrable 0 1 (μ:=volume)).1.integrableOn
  intro t
  exact mul_le_mul_of_nonneg_right (max_le (loss_pos u₁ p n t)
    ((min_le_right _ _).trans
      (work_le u₁ a.continuous b.continuous j.continuous p n t))) ((ps n).speed_bounds _).1
end Geometry
end Label
end Material
end Recovery

end

/-! ## Recovering a pointwise lower bound from measurable tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

open Weighted
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {τ m₁ : ℝ → ℝ} {Z₀ : ℕ → ℝ → ℝ} {V₀ : ℝ → ℝ}

theorem compare_local {μ : Measure ℝ} (a : Integrable f μ) (b : Integrable g μ)
    (h : ∀ S : Set ℝ,MeasurableSet S → (∫ t in S,f t ∂μ)≤∫ t in S,g t ∂μ) :
    ∀ᵐ t ∂μ,f t≤g t := by
  let u := a.aemeasurable.mk f
  let v := b.aemeasurable.mk g
  let S := {t | v t<u t}
  have m : MeasurableSet S := measurableSet_lt b.aemeasurable.measurable_mk a.aemeasurable.measurable_mk
  let r := S.indicator (fun x => f x-g x)
  have l : Integrable r μ := (a.sub b).indicator m
  have i : ∀ᵐ t ∂μ,0≤r t := by
    filter_upwards [a.aemeasurable.ae_eq_mk,b.aemeasurable.ae_eq_mk] with t y z
    by_cases j : t∈S
    · rw [show r t=f t-g t from indicator_of_mem j _,y,z]
      exact sub_nonneg.mpr (le_of_lt j)
    exact le_of_eq (indicator_of_notMem j _).symm
  have e : (∫ t,r t ∂μ)=0 := by
    apply le_antisymm _ (integral_nonneg_of_ae i)
    rw [show r=S.indicator (fun x => f x-g x) from rfl,integral_indicator m,
      integral_sub a.integrableOn b.integrableOn]
    exact sub_nonpos.mpr (h S m)
  have o := (integral_eq_zero_iff_of_nonneg_ae i l).mp e
  filter_upwards [a.aemeasurable.ae_eq_mk,b.aemeasurable.ae_eq_mk,o] with t y z k
  by_contra! j
  have p : t∈S := by rw [y,z] at j; exact j
  have n : f t-g t=0 := (indicator_of_mem p (fun x => f x-g x)).symm.trans k
  exact (sub_pos.mpr j).ne' n
end Material
end Recovery

end

/-! ## The dual bound and its time marginal -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

namespace Geometry
variable (r₀ : PeriodicRegularPosition) (k₀ : 0<K)

open Oscillation.Rotor Planar Average
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
variable {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {r₁ : ℕ → ℝ}

def LocalLimit (u₁ : Batch ps c C) (q d₁ : ℝ → ℝ) : Prop :=
  Integrable d₁ clockVol ∧ ∀ S : Set ℝ,MeasurableSet S →
    Tendsto (fun n => ∫ t in S,expenditure u₁ q n t ∂clockVol) atTop
      (𝓝 (∫ t in S,d₁ t ∂clockVol))

theorem Profile.dual_lower (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (j : ContDiff ℝ 1 q)
    (p : ∀ x∈Icc 0 1,0≤q x) {d₁ : ℝ → ℝ} (h : LocalLimit u₁ q d₁) :
    ∀ᵐ t ∂clockVol,deriv τ t*workLimit m₁ Y₁ Y₂ f g q t≤d₁ t := by
  have m : ∀ᵐ t ∂clockVol,∀ n : ℕ,
      clip n (workLimit m₁ Y₁ Y₂ f g q t)*deriv τ t≤d₁ t := by
    refine ae_all_iff.mpr fun n => compare_local
      (v₁.clipped a b j (Nat.cast_nonneg n)).1 h.1 (fun S i => ?_)
    exact v₁.local_bound a b j p (Nat.cast_nonneg n) i (h.2 S i)
  filter_upwards [m,v₁.clock.speed_range] with t k l
  obtain ⟨n,y⟩ := exists_nat_gt (workLimit m₁ Y₁ Y₂ f g q t)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right ((min_eq_right y.le).symm.trans_le (le_max_right 0 _))
    l.1).trans (k n)

def rateLoss (T : ℝ) (m₁ τ : ℝ → ℝ) (t) := T + m₁ 0 - m₁ 1 - deriv τ t

theorem expenditure_one (u₁ : Batch ps c C) (n s) :
    expenditure u₁ (fun _ => 1) n s=(ps n).span-weights ps n s := by
  have e : lossTest u₁ (fun _ => 1) n s=(ps n).loss ((ps n).phys (trim s)) := by
    unfold lossTest
    dsimp only
    rw [pair_const,one_mul]
    exact frame_cost u₁ n _ (trim_mem s)
  rw [expenditure,e,weights,Flow.alpha]
  have p := (ps n).pos_loss ((ps n).phys (trim s))
  field_simp
  ring

theorem Profile.total_limit (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) :
    LocalLimit u₁ (fun _ => 1) (rateLoss T m₁ τ) := by
  have l : Integrable (deriv τ) clockVol := v₁.clock.scale.ac.intervalIntegrable_deriv.1
  refine ⟨(integrable_const _).sub l,?_⟩
  intro S j
  have p := v₁.clock.weak_sets (integrable_const (1:ℝ)) j
  simp only [one_mul] at p
  have y : Tendsto (fun n => ∫ _t in S,(ps n).span ∂clockVol)
      atTop (𝓝 (∫ _t in S,T+m₁ 0-m₁ 1 ∂clockVol)) := by
    simp only [setIntegral_const,smul_eq_mul]
    exact tendsto_const_nhds.mul v₁.clock.span
  simp only [expenditure_one,rateLoss]
  rw [integral_sub (integrable_const _) l.integrableOn]
  apply (y.sub p).congr'
  exact Eventually.of_forall fun n =>
    (integral_sub (integrable_const _) (weights_ct ps n |>.intervalIntegrable 0 1
      (μ:=volume)).1.integrableOn).symm
end Geometry
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.clip_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.clip_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.loss_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.clipped
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.expenditure_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.local_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.compare_local
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.dual_lower
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.expenditure_one
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Geometry.Profile.total_limit

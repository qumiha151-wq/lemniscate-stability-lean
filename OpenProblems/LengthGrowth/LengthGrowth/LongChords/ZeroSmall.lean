import LengthGrowth.LongChords.ZeroBounds

/-! # The small-stress condition from the regularized physical loss -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

variable {ψ : ℝ → ℝ} {δ : ℝ}

def dampedCost (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  item μ Y₁ Y₂ (weightAt μ Y₁ Y₂ (damp (delta n))) s*deriv τ s

theorem Limit.mass_cap (e : Limit z₁ τ μ Y₁ Y₂) (i : s∈unitSeg) : μ s≤M^2 :=
  le_of_tendsto (e.clocks.energy.tendsto_at i) (Eventually.of_forall fun n =>
    (le_abs_self _).trans ((ps n).mass_bound i))

theorem Limit.damped_bound (e : Limit z₁ τ μ Y₁ Y₂) (l : SmallLoss ps) :
    ∃ f : ℝ → ℝ,Integrable f clockVol ∧
      ∀ᵐ s ∂clockVol,∀ n,dampedCost τ μ Y₁ Y₂ n s≤f s := by
  obtain ⟨B,h⟩ := l
  have u (n : ℕ) := e.stress_integral (damp_ct (delta_pos n)) (damp_nn _)
    (fun j => h j _ (delta_pos n))
  apply increasing_budget (J:=dampedCost τ μ Y₁ Y₂) (fun n => (u n).1) _ _ (fun n => (u n).2)
  · filter_upwards [e.clocks.speed_range,e.clocks.supported,ae_restrict_mem measurableSet_Ioc]
      with s t y i n
    rw [dampedCost]
    rcases t.1.eq_or_lt with a|a
    · rw [←a,mul_zero]
    have r := (e.regular (Ioc_subset_Icc_self i) (y a)).mass
    apply mul_nonneg _ a.le
    rw [item,total,intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg fun _ => mul_nonneg (damp_nn _ _) (cost_nn r _ _ _)
  filter_upwards [e.clocks.speed_range,e.clocks.supported,ae_restrict_mem measurableSet_Ioc]
    with s t y i n m a
  simp only [dampedCost]
  rcases t.1.eq_or_lt with r|r
  · rw [←r,mul_zero,mul_zero]
  obtain ⟨_,_,_,v⟩ := e.active_visit (Ioc_subset_Icc_self i) (y r)
  apply mul_le_mul_of_nonneg_right _ r.le
  simp only [item,total,intervalIntegral.integral_of_le zero_le_one]
  apply integral_mono (v.damped (delta_pos n)) (v.damped (delta_pos m))
  exact fun _ => mul_le_mul_of_nonneg_right (damp_mono _ a) (cost_nn v.regular.mass _ _ _)

end

/-! ## The spatial limit of the regularized losses -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

variable {ψ : ℝ → ℝ} {δ : ℝ}

def work (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  smallDensity (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s)

def SmallStress (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  (∀ᵐ s ∂clockVol,0<deriv τ s → Integrable (work μ Y₁ Y₂ s) sliceVol) ∧
  Integrable (fun s => total (work μ Y₁ Y₂ s)*deriv τ s) clockVol

theorem Visit.limit_cost (v : Visit z₁ τ μ Y₁ Y₂ σ s D) (a : 0<deriv τ s)
    (h : ∀ n,dampedCost τ μ Y₁ Y₂ n s≤B) :
    let P := fieldX μ Y₁ Y₂ s
    let Q := fieldY μ Y₁ Y₂ s
    Integrable (quotient (μ s) P Q) sliceVol ∧ total (quotient (μ s) P Q) ≤ B/deriv τ s := by
  intro P Q
  rw [total,intervalIntegral.integral_of_le zero_le_one]
  refine real_fatou (fun n => v.damped (delta_pos n)) (fun n =>
    Eventually.of_forall fun _ => mul_nonneg (damp_nn _ _) (cost_nn v.regular.mass _ _ _)) ?_ ?_
  · filter_upwards [v.regular.nz] with x t
    exact (damp_limit (Real.sqrt_pos.mpr t)).mul_const (square μ Y₁ Y₂ s x)
  intro n
  have i := h n
  rw [dampedCost,item,total,intervalIntegral.integral_of_le zero_le_one] at i
  exact (le_div_iff₀ a).mpr i

theorem Visit.small (v : Visit z₁ τ μ Y₁ Y₂ σ s D) (a : 0<deriv τ s)
    (h : ∀ n,dampedCost τ μ Y₁ Y₂ n s≤B) :
    Integrable (work μ Y₁ Y₂ s) sliceVol ∧
    total (work μ Y₁ Y₂ s)*deriv τ s≤(M^2/mean)*B := by
  obtain ⟨l,d⟩ := v.limit_cost a h
  have r := v.regular
  have e := v.limit.mass_cap v.mem
  let P := fieldX μ Y₁ Y₂ s
  let Q := fieldY μ Y₁ Y₂ s
  let g := quotient (μ s) P Q
  have q : ∀ᵐ x ∂sliceVol,work μ Y₁ Y₂ s x ≤ M^2/mean*g x :=
    r.nz.mono fun _ p => small_estimate p r.mass e
  have z : Measurable (work μ Y₁ Y₂ s) :=
    r.radius_ct.sqrt.measurable.mul (gradient_meas P Q)
  have k : Integrable (work μ Y₁ Y₂ s) sliceVol :=
    integrable_of_le_of_le z.aestronglyMeasurable (Eventually.of_forall (small_nn _ _))
      q (integrable_const 0) (l.const_mul _)
  have u := integral_mono_ae k (l.const_mul _) q
  rw [integral_const_mul] at u
  have i : 0≤M^2/mean := div_nonneg (sq_nonneg _) cycle.mean_pos.le
  refine ⟨k,?_⟩
  rw [total,intervalIntegral.integral_of_le zero_le_one]
  rw [total,intervalIntegral.integral_of_le zero_le_one] at d
  rw [←le_div_iff₀ a,mul_div_assoc]
  exact u.trans (mul_le_mul_of_nonneg_left d i)

end

/-! ## From the physical loss hypothesis to condition (9) -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

namespace Limit
variable (e₀ : Limit z₁ τ μ Y₁ Y₂)
include e₀

theorem work_version : Version τ (work μ Y₁ Y₂) :=
  e₀.rad_version.sqrt.mul (e₀.versions.1.2.sq.add e₀.versions.2.2.sq)

theorem small_stress (l : SmallLoss ps) : SmallStress τ μ Y₁ Y₂ := by
  obtain ⟨f,i,h⟩ := e₀.damped_bound l
  have u : ∀ᵐ s ∂clockVol,0<deriv τ s →
      Integrable (work μ Y₁ Y₂ s) sliceVol ∧
      total (work μ Y₁ Y₂ s)*deriv τ s≤(M^2/mean)*f s := by
    filter_upwards [h,e₀.clocks.supported,ae_restrict_mem measurableSet_Ioc] with s r p q t
    obtain ⟨_,_,_,w⟩ := e₀.active_visit (Ioc_subset_Icc_self q) (p t)
    exact w.small t r
  refine ⟨u.mono (fun _ v k => (v k).1),?_⟩
  have a := e₀.work_version.integrate.mul (measurable_deriv τ).aestronglyMeasurable
  apply ((i.abs.const_mul (M^2/mean)).mono' a ?_).congr (gate_mul e₀.clocks _)
  filter_upwards [u] with s t
  have o := div_nonneg (sq_nonneg M) cycle.mean_pos.le
  rw [Real.norm_eq_abs,Pi.mul_apply,gate]
  split
  next p =>
    have b : 0≤total (work μ Y₁ Y₂ s) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => small_nn _ _ _)
    rw [abs_of_nonneg (mul_nonneg b p.le)]
    exact (t p).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) o)
  rw [zero_mul,abs_zero]
  exact mul_nonneg o (abs_nonneg _)
end Limit

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.damped_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.limit_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.small
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.small_stress

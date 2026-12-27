import LengthGrowth.LongChords.MovingDualTests

/-! # Passing bounded slice limits through the clock -/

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

open Weighted
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {τ m₁ : ℝ → ℝ} {Z₀ : ℕ → ℝ → ℝ} {V₀ : ℝ → ℝ}

theorem Clocks.weak_sets (cl : Clocks ps τ m₁) (i : Integrable f clockVol)
    {S : Set ℝ} (r : MeasurableSet S) :
    Tendsto (fun n => ∫ t in S,f t*weights ps n t ∂clockVol)
      atTop (𝓝 (∫ t in S,f t*deriv τ t ∂clockVol)) := by
  have h (g : ℝ → ℝ) : (∫ t,S.indicator f t*g t ∂clockVol)=∫ t in S,f t*g t ∂clockVol := by
    simp only [←indicator_mul_left,integral_indicator r]
  have j := cl.weak_star (i.indicator r)
  simp only [h] at j
  apply j.congr'
  refine Eventually.of_forall fun n => integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t a
  rw [weights,trim_eq (Ioc_subset_Icc_self a)]

theorem Clocks.speed_range (cl : Clocks ps τ m₁) :
    ∀ᵐ t ∂clockVol,deriv τ t∈Icc 0 (T+M^2) := by
  rw [clockVol,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ i => cl.bounds i

theorem Weighted.Observes.difference (h : Observes (weights ps) Z₀ V₀ (T+M^2) C) (t) :
    Tendsto (fun n => Z₀ n t*weights ps n t-readAt (weights ps) V₀ t*weights ps n t)
      atTop (𝓝 0) := by
  have i := (h.convergence t).const_mul (T+M^2)
  rw [mul_zero] at i
  have p := i.sqrt
  rw [Real.sqrt_zero] at p
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun n => abs_nonneg _) _ p
  intro n
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,←sub_mul,mul_pow,Real.dist_eq,sq_abs]
  obtain ⟨a,b⟩ := h.weight n t
  have k := mul_le_mul_of_nonneg_right b
    (mul_nonneg a (sq_nonneg (Z₀ n t-readAt (weights ps) V₀ t)))
  linarith only [k]

theorem Weighted.Observes.error (h : Observes (weights ps) Z₀ V₀ (T+M^2) C)
    (a : ∀ n,Measurable (Z₀ n)) (S : Set ℝ) :
    Tendsto (fun n => ∫ t in S, Z₀ n t*weights ps n t-
      readAt (weights ps) V₀ t*weights ps n t ∂clockVol) atTop (𝓝 0) := by
  have b := (dist_nonneg.trans (h.size 0 0))
  have p := h.measurable (fun n => (weights_ct ps n).measurable) a
  rw [←show (∫ _x in S,(0:ℝ) ∂clockVol)=0 from integral_zero ..]
  apply tendsto_integral_of_dominated_convergence (fun _ => (C+C)*(T+M^2)) _
    (integrable_const _) _ (Eventually.of_forall h.difference)
  · intro n
    have u := (weights_ct ps n).measurable
    exact (((a n).mul u).sub (p.mul u)).aestronglyMeasurable
  intro n
  refine Eventually.of_forall fun t => ?_
  obtain ⟨i,j⟩ := h.weight n t
  have l := h.size n t
  have k := h.value_bound t
  rw [Real.dist_eq,sub_zero] at l k
  rw [Real.norm_eq_abs,←sub_mul,abs_mul,abs_of_nonneg i]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add l k)) j i (by positivity)
end Material
end Recovery

end

/-! ## Passage to the limit on every measurable time set -/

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

theorem Clocks.pass (cl : Clocks ps τ m₁)
    (h : Observes (weights ps) Z₀ (fun t => V₀ (trim t)) (T+M^2) C)
    (a : ∀ n,Continuous (Z₀ n)) :
    Integrable (fun t => V₀ t*deriv τ t) clockVol ∧
      ∀ S : Set ℝ,MeasurableSet S →
      Tendsto (fun n => ∫ t in S,Z₀ n t*weights ps n t ∂clockVol) atTop
        (𝓝 (∫ t in S,V₀ t*deriv τ t ∂clockVol)) := by
  let g := readAt (weights ps) (fun t => V₀ (trim t))
  have r : Measurable g :=
    h.measurable (fun n => (weights_ct ps n).measurable) (fun n => (a n).measurable)
  have b (t) : ‖g t‖≤C := by
    simpa only [dist_zero_right] using h.value_bound t
  have i : Integrable g clockVol :=
    (integrable_const C).mono' r.aestronglyMeasurable (Eventually.of_forall b)
  have e : (fun t => g t*deriv τ t)=ᵐ[clockVol] fun t => V₀ t*deriv τ t := by
    filter_upwards [cl.supported,cl.speed_range,ae_restrict_mem measurableSet_Ioc] with t l j y
    rcases j.1.eq_or_lt with u|u
    · simp only [←u,mul_zero]
    have v : 0<topSpeed (weights ps) t := l u
    simp only [g,readAt,if_pos v,trim_eq (Ioc_subset_Icc_self y)]
  refine ⟨(cl.scale.ac.intervalIntegrable_deriv.1.bdd_mul r.aestronglyMeasurable
    (Eventually.of_forall b)).congr e,?_⟩
  intro S l
  have t := (h.error (fun n => (a n).measurable) S).add (cl.weak_sets i l)
  rw [zero_add,integral_congr_ae (ae_restrict_of_ae (s:=S) e)] at t
  apply t.congr'
  refine Eventually.of_forall fun n => ?_
  have u := ((a n).mul (weights_ct ps n)).intervalIntegrable 0 1 (μ:=volume)
  have z : Integrable (fun t => g t*weights ps n t) clockVol :=
    ((weights_ct ps n).intervalIntegrable 0 1 (μ:=volume)).1.bdd_mul
      r.aestronglyMeasurable (Eventually.of_forall b)
  dsimp only
  rw [integral_sub (f:=fun t => Z₀ n t*weights ps n t) (u.1.integrableOn (s:=S)) (z.integrableOn (s:=S))]
  exact sub_add_cancel _ _
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.weak_sets
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.speed_range
#print axioms LengthGrowth.LongChords.Recovery.Material.Weighted.Observes.difference
#print axioms LengthGrowth.LongChords.Recovery.Material.Weighted.Observes.error
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.pass

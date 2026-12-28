import LengthGrowth.LongChords.ZeroSmallChord

/-! # Limits of the retained loss -/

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
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

def chargeZero (k d : ℝ) (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s x : ℝ) :=
  minus k d (deriv (canon Y₁ s) x/μ s) (deriv (canon Y₂ s) x/μ s)

def debt (k d : ℝ) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  item μ Y₁ Y₂ (chargeZero k d μ Y₁ Y₂) s*deriv τ s

theorem bound_item (l : 0<k) (e : 0<d) (i : 0<h) (v : Visit z₁ τ μ Y₁ Y₂ σ s D) :
    ∀ᵐ x ∂sliceVol, ‖target k d h μ Y₁ Y₂ s x*square μ Y₁ Y₂ s x‖≤
      (4/k)*square μ Y₁ Y₂ s x := by
  filter_upwards [target_cap l e i v] with x z
  have r : 0≤square μ Y₁ Y₂ s x := cost_nn v.regular.mass _ _ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg z.1 r)]
  exact mul_le_mul_of_nonneg_right z.2 r

theorem debt_limit (l : 0<k) (e : 0<d) (v : Visit z₁ τ μ Y₁ Y₂ σ s D) :
    Tendsto (atLoss k d τ μ Y₁ Y₂ s) (𝓝[>] 0) (𝓝 (debt k d τ μ Y₁ Y₂ s)) := by
  have u := v.limit.fst.canon.bv _ v.mem
  have w := v.limit.snd.canon.bv _ v.mem
  suffices t : Tendsto (fun h => item μ Y₁ Y₂ (target k d h μ Y₁ Y₂) s)
      (𝓝[>] 0) (𝓝 (item μ Y₁ Y₂ (chargeZero k d μ Y₁ Y₂) s)) from t.mul_const _
  simp only [item,total,intervalIntegral.integral_of_le zero_le_one]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => 4/k*square μ Y₁ Y₂ s x)
    _ _ (v.basic.1.const_mul _)
  · filter_upwards [ae_restrict_of_ae u.localBV.ae_differentiableAt,
      ae_restrict_of_ae w.localBV.ae_differentiableAt] with x a b
    exact (weight_small l e a.hasDerivAt b.hasDerivAt u.measurable w.measurable (μ s)).mul_const _
  · filter_upwards [self_mem_nhdsWithin] with h i
    exact (target_slice l e i v.limit v.mem).aestronglyMeasurable.mul v.basic.1.aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with h i
  exact bound_item l e i v

theorem scaled_limit (l : 0<k) (e : 0<d) (a : Limit z₁ τ μ Y₁ Y₂) :
    ∀ᵐ s ∂clockVol,Tendsto (atLoss k d τ μ Y₁ Y₂ s) (𝓝[>] 0)
      (𝓝 (debt k d τ μ Y₁ Y₂ s)) := by
  filter_upwards [on_clock,a.clocks.supported,a.clocks.speed_range] with s u j r
  rcases r.1.eq_or_lt with i|i
  · unfold atLoss debt
    simp only [←i,mul_zero]
    exact tendsto_const_nhds
  obtain ⟨_,_,_,v⟩ := a.active_visit u (j i)
  exact debt_limit l e v
end Cap

end

/-! ## Loss limit on arbitrary intervals -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

open Equation

theorem loss_meas (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂) :
    AEStronglyMeasurable (fun s => atLoss k d τ μ Y₁ Y₂ s h) clockVol :=
  (((pay l e i a).lower a).meas.mul (measurable_deriv τ).aestronglyMeasurable).congr
    (gate_mul a.clocks _)

theorem loss_dom (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂) :
    ∀ᵐ s ∂clockVol,‖atLoss k d τ μ Y₁ Y₂ s h‖≤4/k*(T+M^2) := by
  filter_upwards [on_clock,a.clocks.supported,a.clocks.speed_range,a.slice_budget]
    with s u j r t
  have z : 0≤4/k := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left t z)
  rw [atLoss,norm_mul,Real.norm_eq_abs (deriv τ s),abs_of_nonneg r.1,←mul_assoc]
  rcases r.1.eq_or_lt with w|w
  · simp only [←w,mul_zero,le_refl]
  obtain ⟨_,_,_,v⟩ := a.active_visit u (j w)
  apply mul_le_mul_of_nonneg_right _ w.le
  simp only [item,total,intervalIntegral.integral_of_le zero_le_one]
  rw [←integral_const_mul]
  exact norm_integral_le_of_norm_le (v.basic.1.const_mul _) (bound_item l e i v)

theorem strip_limit (o : Strip t s)
    (g₁ : Integrable g clockVol)
    (u : ∀ᶠ h in 𝓝[>] (0:ℝ),AEStronglyMeasurable (fun x => F x h) clockVol)
    (v : ∀ᶠ h in 𝓝[>] (0:ℝ),∀ᵐ x ∂clockVol,‖F x h‖≤g x)
    (w : ∀ᵐ x ∂clockVol,Tendsto (F x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (during t s F) (𝓝[>] 0) (𝓝 (∫ x in t..s,f x)) := by
  unfold during
  simp only [←clock_read o]
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact u.mono fun h a => a.restrict
  · exact v.mono fun h a => ae_restrict_of_ae a
  · exact g₁.restrict
  exact ae_restrict_of_ae w

theorem during_limit (l : 0<k) (e : 0<d) (a : Limit z₁ τ μ Y₁ Y₂) (o : Strip t s) :
    Tendsto (during t s (atLoss k d τ μ Y₁ Y₂)) (𝓝[>] 0)
      (𝓝 (∫ x in t..s,debt k d τ μ Y₁ Y₂ x)) := by
  apply strip_limit o (integrable_const (4/k*(T+M^2))) _ _ (scaled_limit l e a)
  · filter_upwards [self_mem_nhdsWithin] with h i
    exact loss_meas l e i a
  filter_upwards [self_mem_nhdsWithin] with h i
  exact loss_dom l e i a
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.scaled_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.during_limit

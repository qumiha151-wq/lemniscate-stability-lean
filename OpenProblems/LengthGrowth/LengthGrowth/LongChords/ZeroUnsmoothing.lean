import LengthGrowth.LongChords.ZeroInversion

/-! # Limit of the regular response at zero smoothing -/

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

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

theorem dominated {ν : Measure ℝ} (u : Integrable g ν)
    (m : ∀ d,0<d → AEStronglyMeasurable (F d) ν)
    (v : ∀ d,0<d → ∀ᵐ x ∂ν,‖F d x‖≤g x)
    (h : ∀ᵐ x ∂ν,Tendsto (fun d => F d x) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable f ν ∧ Tendsto (fun d => ∫ x,F d x ∂ν) (𝓝[>] 0) (𝓝 (∫ x,f x ∂ν)) := by
  have y := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => m _ (inward_pos n)) (h.mono fun _ i => i.comp inward_limit)
  refine ⟨u.mono' y ?_,tendsto_integral_filter_of_dominated_convergence g
    (by filter_upwards [self_mem_nhdsWithin] with d i;exact m _ i)
    (by filter_upwards [self_mem_nhdsWithin] with d i;exact v _ i) u h⟩
  filter_upwards [ae_all_iff.mpr (fun n => v _ (inward_pos n)),h] with x j t
  exact le_of_tendsto' (t.norm.comp inward_limit) j

theorem total_dominated (u : Integrable g sliceVol)
    (m : ∀ d,0<d → AEStronglyMeasurable (F d) sliceVol)
    (v : ∀ d,0<d → ∀ᵐ x ∂sliceVol,‖F d x‖≤g x)
    (h : ∀ᵐ x ∂sliceVol,Tendsto (fun d => F d x) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable f sliceVol ∧ Tendsto (fun d => total (F d)) (𝓝[>] 0) (𝓝 (total f)) := by
  simp only [total,intervalIntegral.integral_of_le zero_le_one]
  exact dominated u m v h

theorem clock_dominated (o : Strip t s) (u : Integrable g clockVol)
    (m : ∀ d,0<d → Integrable (F d) clockVol)
    (v : ∀ d,0<d → ∀ᵐ x ∂clockVol,‖F d x‖≤g x)
    (h : ∀ᵐ x ∂clockVol,Tendsto (fun d => F d x) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable f clockVol ∧
    Tendsto (fun d => ∫ x in t..s,F d x) (𝓝[>] 0) (𝓝 (∫ x in t..s,f x)) := by
  have j := fun d i => (m d i).aestronglyMeasurable
  simp only [←clock_read o]
  exact ⟨(dominated u j v h).1,
    (dominated u.restrict (fun d i => (j d i).restrict)
      (fun d i => ae_restrict_of_ae (v d i)) (ae_restrict_of_ae h)).2⟩

theorem recoil_bound (l : 0<k) (v : 0<N (P₁ x) (P₂ x)) (p : DifferentiableAt ℝ P₁ x)
    (q : DifferentiableAt ℝ P₂ x) (y : Planar.rad P₁ P₂ x≤M) (d) :
    ‖recoiling k d P₁ P₂ x‖≤6/k*√M*smallDensity P₁ P₂ x := by
  have t := rad_nn P₁ P₂ x
  have b : |deriv P₁ x|≤√(gradient P₁ P₂ x) := coord ..
  have a : amplitude P₁ P₂ x≤√M := Real.sqrt_le_sqrt y
  rw [Real.norm_eq_abs,recoiling,abs_mul,abs_neg,direction,abs_mul,abs_of_nonneg t]
  refine (mul_le_mul (bend_est l v p q d) (mul_le_mul_of_nonneg_left b t)
    (by positivity) (by positivity)).trans ?_
  rw [show 6/k*√(gradient P₁ P₂ x)*(Planar.rad P₁ P₂ x*√(gradient P₁ P₂ x))=
    6/k*Planar.rad P₁ P₂ x*(√(gradient P₁ P₂ x))^2 by ring,Real.sq_sqrt (grad_nn ..),
    smallDensity,←amp_sq,pow_two]
  have g := amp_nn P₁ P₂ x
  have n := grad_nn P₁ P₂ x
  rw [←mul_assoc,←mul_assoc]
  gcongr

end Cap

end

/-! ## Unsmoothing the regular velocity integral -/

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

variable {A₁ A₂ : ℝ → ℝ} {α : ℝ}

open Fiber

open Oscillation Oscillation.Rotor

open Dissipation.Gradient (squareCost)

theorem recoil_limit (l : 0<k) (w : Fiber m M f g P₁ P₂) :
    Integrable (recoiling k 0 P₁ P₂) sliceVol ∧
    Tendsto (fun d => total (recoiling k d P₁ P₂)) (𝓝[>] 0) (𝓝 (total (recoiling k 0 P₁ P₂))) := by
  apply total_dominated (w.finite.const_mul (6/k*√M))
  · intro d e
    have v := ((w.tame l e).limit_int (w.point l e)).div_const (log 2)
    have h : Integrable (recoiling k d P₁ P₂) sliceVol := by
      simpa only [mul_div_cancel_left₀ _ log_two.ne'] using! v
    exact h.aestronglyMeasurable
  · exact fun d _ => (w.smooth_ae zero_le_one).mono fun x j =>
      recoil_bound l j.2.2 j.1 j.2.1 (w.top _) d
  filter_upwards [w.nz] with x t
  have j := lt_of_lt_of_le (inv_pos.mpr (rad_pos t)) (smoothed_size t 0)
  exact ((linear_zero l j _ _).neg.mul_const _).mono_left nhdsWithin_le_nhds

theorem return_zero (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂) :
    ∀ᵐ x ∂clockVol,Tendsto (fun d => returned k d τ μ Y₁ Y₂ x) (𝓝[>] 0)
      (𝓝 (returned k 0 τ μ Y₁ Y₂ x)) := by
  filter_upwards [on_clock,v.clocks.supported,v.clocks.speed_range,j.1] with x a b c t
  rcases c.1.eq_or_lt with i|i
  · simp only [returned,deposit,driver,←i,mul_zero,zero_div,zero_mul]
    exact tendsto_const_nhds
  obtain ⟨_,_,_,s⟩ := v.active_visit a (b i)
  have w := to_fiber s (t i)
  exact ((recoil_limit l w).2.add (recoil_limit l w.flip).2).const_mul _

theorem clock_return (l : 0<k) (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂)
    (o : Strip t s) :
    Integrable (returned k 0 τ μ Y₁ Y₂) clockVol ∧
    Tendsto (fun d => ∫ x in t..s,returned k d τ μ Y₁ Y₂ x) (𝓝[>] 0)
      (𝓝 (∫ x in t..s,returned k 0 τ μ Y₁ Y₂ x)) := by
  let B := 6/k*√M
  have ub (d : ℝ) (e : 0<d) {m : ℝ} {f g P₁ P₂ : ℝ → ℝ} (w : Fiber m M f g P₁ P₂) :
      |total (recoiling k d P₁ P₂)|≤B*total (smallDensity P₁ P₂) := by
    rw [←total_scale]
    simp only [total,intervalIntegral.integral_of_le zero_le_one]
    rw [←Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (w.finite.const_mul B)
      ((w.smooth_ae zero_le_one).mono fun x a => recoil_bound l a.2.2 a.1 a.2.1 (w.top x) d)
  apply clock_dominated o (j.2.const_mul (3*mean/c*(2*B)))
    (fun _ e => (return_L1 l e v j).1) _ (return_zero l v j)
  intro d e
  filter_upwards [on_clock,v.clocks.supported,v.clocks.speed_range,j.1] with x a b u t
  rw [returned,deposit,driver,Real.norm_eq_abs,abs_mul]
  rcases u.1.eq_or_lt with i|i
  · rw [←i];simp
  obtain ⟨_,_,_,s⟩ := v.active_visit a (b i)
  have w := to_fiber s (t i)
  have q := ub d e w.flip
  rw [flipSmall (fieldY μ Y₁ Y₂ x)] at q
  have y := cycle.mean_pos
  have n := (z₁.base 0).pos
  have z : 0≤B := by unfold B; positivity
  have z₁ : 0≤total (work μ Y₁ Y₂ x) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => small_nn ..
  rw [abs_div,abs_of_pos (v.pos a),neg_mul,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) n (lower_mass v a))
    ((abs_add_le ..).trans (add_le_add (ub d e w) q)) (abs_nonneg _) (by positivity)).trans ?_
  unfold work
  exact le_of_eq (by ring)

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.clock_dominated
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.recoil_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.clock_return

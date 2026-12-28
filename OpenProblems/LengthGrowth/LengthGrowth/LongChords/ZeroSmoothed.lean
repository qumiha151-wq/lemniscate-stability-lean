import LengthGrowth.LongChords.ZeroJoint

/-! # Return in clock L1 and the smoothed inequality -/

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

def driver (τ μ : ℝ → ℝ) (s) := -3*mean*deriv τ s/μ s
def returned (k d : ℝ) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  deposit k d (driver τ μ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s)

def workMajor (c M k d : ℝ) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s : ℝ) :=
  3*mean/c*responseK M k d*(total (work μ Y₁ Y₂ s)*deriv τ s)

theorem response_at (k d τ μ Y₁ Y₂ s) :
    regular k d τ μ Y₁ Y₂ s=response k d (μ s) (driver τ μ s)
      (canon Y₁ s) (canon Y₂ s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) := by
  ext h
  unfold regular response regularR direction driver
  rw [flipRad (fieldY μ Y₁ Y₂ s)]
  simp only [mul_assoc]

theorem lower_mass (v : Limit z₁ τ μ Y₁ Y₂) (q : s∈unitSeg) : c≤μ s :=
  ge_of_tendsto' (v.clocks.energy.tendsto_at q) (fun n => (z₁.base n).low _ ((ps n).within q))

theorem return_ae (l : 0<k) (e : 0<d) (v : Limit z₁ τ μ Y₁ Y₂)
    (j : SmallStress τ μ Y₁ Y₂) :
    ∀ᵐ s ∂clockVol,Tendsto (workScale k d τ μ Y₁ Y₂ s) (𝓝[>] 0)
      (𝓝 (returned k d τ μ Y₁ Y₂ s*log 2)) ∧
      ∀ r,0<r → ‖workScale k d τ μ Y₁ Y₂ s r‖≤workMajor c M k d τ μ Y₁ Y₂ s := by
  filter_upwards [on_clock,v.clocks.speed_range,v.clocks.supported,j.1] with s q y u h
  rcases y.1.eq_or_lt with i|i
  · have z : workScale k d τ μ Y₁ Y₂ s=(fun _ => 0) := by
      ext r
      simp [workScale,regular,logInt,workAt,pair,regularR,←i]
    simp [z,workMajor,returned,deposit,driver,←i]
  obtain ⟨_,_,_,a⟩ := v.active_visit q (u i)
  have w := to_fiber a (h i)
  unfold workScale
  rw [response_at]
  refine ⟨w.response_limit l e _,fun r p => ?_⟩
  rw [Real.norm_eq_abs]
  apply le_trans (w.response_bound l e p _)
  have z := cycle.mean_pos
  have n := (z₁.base 0).pos
  have t : 0≤total (work μ Y₁ Y₂ s) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => small_nn ..
  have f := response_nonneg M k d
  have a₁ := v.pos q
  rw [driver,abs_div,abs_of_pos a₁,abs_of_neg (by
    rw [neg_mul,neg_mul];exact neg_neg_of_pos (by positivity))]
  simp only [neg_mul,neg_neg]
  unfold workMajor
  rw [work] at *
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) n (lower_mass v q)) (mul_nonneg f t))
  exact le_of_eq (by ring)
end Cap

end

/-! ## Convergence in clock L1 and the smoothed inequality -/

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

theorem clock_L1 (m : ∀ r,0<r → Integrable (fun s => F s r) clockVol)
    (v : Integrable g clockVol)
    (i : ∀ᵐ s ∂clockVol,Tendsto (F s) (𝓝[>] 0) (𝓝 (f s)) ∧
      ∀ r,0<r → ‖F s r‖≤g s) :
    Integrable f clockVol ∧
    Tendsto (fun r => ∫ s,‖F s r-f s‖ ∂clockVol) (𝓝[>] 0) (𝓝 0) := by
  have t := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (m _ (inward_pos n)).aestronglyMeasurable)
    (i.mono fun s u => u.1.comp inward_limit)
  have z : Integrable f clockVol := v.mono' t (i.mono fun _ a =>
    le_of_tendsto a.1.norm (by filter_upwards [self_mem_nhdsWithin] with r p;exact a.2 r p))
  refine ⟨z,?_⟩
  nth_rw 3 [←integral_zero ℝ ℝ (μ:=clockVol)]
  apply tendsto_integral_filter_of_dominated_convergence (fun s => g s+‖f s‖)
  · filter_upwards [self_mem_nhdsWithin] with r p
    exact ((m r p).sub z).norm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r p
    filter_upwards [i] with s u
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add (u.2 _ p) le_rfl)
  · exact v.add z.norm
  exact i.mono fun _ y => tendsto_iff_norm_sub_tendsto_zero.mp y.1

theorem return_L1 (l : 0<k) (e : 0<d) (v : Limit z₁ τ μ Y₁ Y₂)
    (j : SmallStress τ μ Y₁ Y₂) :
    Integrable (returned k d τ μ Y₁ Y₂) clockVol ∧
    Tendsto (fun r => ∫ s,‖workScale k d τ μ Y₁ Y₂ s r-returned k d τ μ Y₁ Y₂ s*log 2‖ ∂clockVol)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨u,y⟩ := clock_L1 (fun r p => workScale_int l e p v) (j.2.const_mul _)
    (return_ae l e v j)
  refine ⟨?_,y⟩
  simpa only [mul_div_cancel_right₀ _ log_two.ne'] using u.div_const (log 2)

theorem return_strip (l : 0<k) (e : 0<d) (v : Limit z₁ τ μ Y₁ Y₂)
    (j : SmallStress τ μ Y₁ Y₂) (o : Strip t s) :
    Tendsto (fun r => logInt r (2*r) (during t s (regular k d τ μ Y₁ Y₂)))
      (𝓝[>] 0) (𝓝 ((∫ x in t..s,returned k d τ μ Y₁ Y₂ x)*log 2)) := by
  have w := return_ae l e v j
  rw [←intervalIntegral.integral_mul_const]
  refine (strip_limit (F:=workScale k d τ μ Y₁ Y₂) o (g:=workMajor c M k d τ μ Y₁ Y₂)
    (j.2.const_mul _) ?_ ?_ (w.mono fun _ y => y.1)).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with r p
    exact (workScale_int l e p v).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r p
    exact w.mono fun _ y => y.2 r p
  filter_upwards [self_mem_nhdsWithin] with r p
  exact (workScale_swap l e p v o).symm

theorem smoothed (l : 0<k) (e : 0<d) (v : Limit z₁ τ μ Y₁ Y₂)
    (j : SmallStress τ μ Y₁ Y₂) (o : Strip t s) :
    readAt k d μ Y₁ Y₂ s+(∫ x in t..s,debt k d τ μ Y₁ Y₂ x)-
      (∫ x in t..s,returned k d τ μ Y₁ Y₂ x)≤readAt k d μ Y₁ Y₂ t :=
  from_return l e v o (return_strip l e v j o)
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.return_ae
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.return_L1
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.smoothed

import LengthGrowth.LongChords.ZeroVelocity

/-! # Square integrability of the regular velocity -/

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

open Angular Equation

theorem time_budget (p : Flow T K M) (s) :
    p.alpha s+p.alpha s*p.loss (p.phys s)=p.span := by
  rw [←mul_one (p.alpha s),mul_assoc,one_mul,←mul_add,Flow.alpha]
  exact div_mul_cancel₀ _ (by have := p.pos_loss (p.phys s);positivity)

theorem physical_bound (p : Flow T K M) (i : s∈unitSeg) :
    clockLoss p (fun _ => 1) s≤T+M^2 := by
  have a : physicalLoss p (fun _ => 1) (p.phys s)=p.loss (p.phys s) := by
    rw [←Geometry.cost p (p.within i).1,physicalLoss,sampleCost]
    simp only [one_mul]
    rfl
  rw [clockLoss,a]
  linarith only [(p.speed_bounds s).1,time_budget p s,p.span_up]

theorem Limit.slice_budget (e : Limit z₁ τ μ Y₁ Y₂) :
    ∀ᵐ s ∂clockVol,total (square μ Y₁ Y₂ s)*deriv τ s≤T+M^2 := by
  apply compare_local e.budget.1 (integrable_const _)
  intro S i
  have t := e.stress_payment (ψ:=fun _ => 1) continuous_const (fun _ => zero_le_one)
  have k (n) : (∫ s in S,clockLoss (ps n) (fun _ => 1) s ∂clockVol)≤
      ∫ _ in S,T+M^2 ∂clockVol :=
    integral_mono_ae (t.integrable n).restrict (integrable_const _)
      (ae_restrict_of_ae (on_clock.mono fun _ j => physical_bound (ps n) j))
  simpa only [item,weightAt,one_mul] using (t.bound e i k).2

theorem r_bound {J : Projection} {P : ℝ → ℝ → ℝ}
    (a : AxisChoice J P (fieldX μ Y₁ Y₂) (fieldY μ Y₁ Y₂))
    (v : Visit z₁ τ μ Y₁ Y₂ σ s D)
    (r : deriv τ s∈Icc 0 (T+M^2)) (i : 0<N (fieldX μ Y₁ Y₂ s x) (fieldY μ Y₁ Y₂ s x)) :
    (regularR τ μ Y₁ Y₂ P s x)^2 ≤
    (9*mean*(T+M^2)*M/c*deriv τ s)*square μ Y₁ Y₂ s x := by
  let U := fieldX μ Y₁ Y₂ s
  let V := fieldY μ Y₁ Y₂ s
  have p := v.regular.mass
  have d := cycle.mean_pos
  have w : 0≤rad U V x := Real.sqrt_nonneg _
  have o := r.1
  have b : (deriv (P s) x)^2≤gradient U V x := by
    rcases a with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_add_of_nonneg_left (sq_nonneg _)
  have l := (mul_le_mul_of_nonneg_left b
    (show 0≤mean*rad U V x/μ s by positivity)).trans (grad_estimate i p)
  have k := (z₁.base 0).pos
  have y := (ps 0).bd
  have z := (ps 0).duration
  have e := positive_mass v.limit v.mem
  have h : (9*mean*deriv τ s*rad U V x/μ s*deriv τ s) ≤
      9*mean*(T+M^2)*M/c*deriv τ s := by
    gcongr
    · exact r.2
    · exact rad_cap v x
  refine le_trans (le_of_eq ?_) (mul_le_mul h l (by positivity) (by positivity))
  change (-3*mean*deriv τ s/μ s*rad U V x*deriv (P s) x)^2=_
  ring

end

/-! ## The regular velocity is square integrable -/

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

open Angular Equation

variable {L : Projection}

def velocityBound (T M c : ℝ) := 9*mean*(T+M^2)*M/c*(T+M^2)

theorem Limit.r_version (e : Limit z₁ τ μ Y₁ Y₂)
    (a : AxisChoice L U (fieldX μ Y₁ Y₂) (fieldY μ Y₁ Y₂)) :
    Version τ (regularR τ μ Y₁ Y₂ U) := by
  have v : Version τ (fun s _ => deriv τ s) :=
    ⟨fun s _ => deriv τ s,(measurable_deriv τ).comp measurable_fst,Eventually.of_forall fun _ _ => EventuallyEq.rfl⟩
  have k : Version τ (fun s => deriv (U s)) := by
    rcases a with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact e.versions.1.2
    exact e.versions.2.2
  exact ((((Version.const τ (-3*mean)).mul v).div (Version.clock e.mu_ct)).mul e.rad_version).mul k

theorem Limit.r_slices (e : Limit z₁ τ μ Y₁ Y₂)
    (a : AxisChoice L U (fieldX μ Y₁ Y₂) (fieldY μ Y₁ Y₂)) :
    ∀ᵐ s ∂clockVol,Integrable (fun x => (regularR τ μ Y₁ Y₂ U s x)^2) sliceVol ∧
      total (fun x => (regularR τ μ Y₁ Y₂ U s x)^2)≤velocityBound T M c := by
  have y := (ps 0).bd
  have z := (ps 0).duration
  have b := (z₁.base 0).pos
  have o := cycle.mean_pos
  filter_upwards [e.clocks.speed_range,on_clock,e.clocks.supported,e.slice_budget] with s r i t l
  rcases r.1.eq_or_lt with k|k
  · have v : 0≤velocityBound T M c := by unfold velocityBound;positivity
    simpa only [regularR,←k,mul_zero,zero_div,zero_mul,zero_pow (by decide : 2≠0),total,
      intervalIntegral.integral_zero] using And.intro (integrable_const (μ:=sliceVol) (0:ℝ)) v
  obtain ⟨_,_,_,w⟩ := e.active_visit i (t k)
  have j := w.basic.1.const_mul (9*mean*(T+M^2)*M/c*deriv τ s)
  have v : Measurable (fun x => (regularR τ μ Y₁ Y₂ U s x)^2) :=
    ((measurable_const.mul w.regular.radius_ct.measurable).mul (measurable_deriv _)).pow_const _
  have d := w.regular.nz.mono fun x p => r_bound a w r p
  have q := integrable_of_le_of_le v.aestronglyMeasurable
    (Eventually.of_forall fun x => sq_nonneg _) d (integrable_const 0) j
  have m := integral_mono_ae q j d
  rw [integral_const_mul] at m
  refine ⟨q,?_⟩
  rw [total,intervalIntegral.integral_of_le zero_le_one]
  rw [total,intervalIntegral.integral_of_le zero_le_one,mul_comm] at l
  rw [mul_assoc] at m
  exact m.trans (mul_le_mul_of_nonneg_left l (by positivity))

theorem Limit.r_square (e : Limit z₁ τ μ Y₁ Y₂)
    (a : AxisChoice L U (fieldX μ Y₁ Y₂) (fieldY μ Y₁ Y₂)) :
    Integrable (fun s => total (fun x => (regularR τ μ Y₁ Y₂ U s x)^2)) clockVol := by
  have i := (e.r_version a).sq.integrate
  apply (integrable_const (velocityBound T M c)).mono' (i.congr ?_)
  · filter_upwards [e.r_slices a] with s h
    rw [Real.norm_eq_abs,total,abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => sq_nonneg _))]
    exact h.2
  filter_upwards [e.clocks.speed_range] with s p
  rw [gate]
  split
  · rfl
  next h =>
    have j := p.1.antisymm (le_of_not_gt h)
    simp [regularR,←j,total]

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.slice_budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.r_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.r_slices
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.r_square

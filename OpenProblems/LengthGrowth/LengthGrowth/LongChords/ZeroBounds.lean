import LengthGrowth.LongChords.ZeroPhysical

/-! # Dissipation budgets and coercivity at small stress -/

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

theorem physical_one (p : Flow T K M) :
    (∫ t in 0..T,physicalLoss p (fun _ => 1) t)≤M^2 := by
  have h : (∫ t in 0..T,physicalLoss p (fun _ => 1) t)=∫ t in 0..T,p.loss t := by
    apply intervalIntegral.integral_congr
    intro t i
    rw [uIcc_of_le p.duration.le] at i
    rw [←Geometry.cost p i.1,physicalLoss,sampleCost]
    simp only [one_mul]
    rfl
  rw [h]
  linarith only [p.total (right_mem_Icc.mpr p.duration.le),p.positive T,
    p.bounded (left_mem_Icc.mpr p.duration.le)]

theorem Limit.budget (e : Limit z₁ τ μ Y₁ Y₂) :
    Integrable (fun s => total (square μ Y₁ Y₂ s)*deriv τ s) clockVol ∧
    (∫ s,total (square μ Y₁ Y₂ s)*deriv τ s ∂clockVol)≤M^2 := by
  simpa only [item,weightAt,one_mul] using e.stress_integral (ψ:=fun _ => 1)
    continuous_const (fun _ => zero_le_one) (fun n => physical_one (ps n))

theorem increasing_budget (i : ∀ n,Integrable (J n) clockVol)
    (p : ∀ᵐ s ∂clockVol,∀ n,0≤J n s) (l : ∀ᵐ s ∂clockVol,Monotone (fun n => J n s))
    (b : ∀ n,(∫ s,J n s ∂clockVol)≤B) :
    ∃ f : ℝ → ℝ,Integrable f clockVol ∧ ∀ᵐ s ∂clockVol,∀ n,J n s≤f s := by
  let R (n) (s) := ENNReal.ofReal (J n s)
  let g (s) := ⨆ n,R n s
  have m (n) : AEMeasurable (R n) clockVol := (i n).aemeasurable.ennreal_ofReal
  have a : AEMeasurable g clockVol := AEMeasurable.iSup m
  have d : ∀ᵐ s ∂clockVol,Monotone (fun n => R n s) :=
    l.mono fun _ u _ _ t => ENNReal.ofReal_le_ofReal (u t)
  have v : (∫⁻ s,g s ∂clockVol)≠⊤ := by
    unfold g
    rw [lintegral_iSup' m d]
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=B))
    refine iSup_le fun n => ?_
    rw [show (∫⁻ s,R n s ∂clockVol)=ENNReal.ofReal (∫ s,J n s ∂clockVol) from
      (ofReal_integral_eq_lintegral_ofReal (i n) (p.mono fun _ o => o n)).symm]
    exact ENNReal.ofReal_le_ofReal (b n)
  refine ⟨_,integrable_toReal_of_lintegral_ne_top a v,?_⟩
  filter_upwards [ae_lt_top' a v,p] with s t q n
  have e : R n s≤g s := le_iSup (fun n => R n s) n
  exact (ENNReal.toReal_ofReal (q n)).symm.trans_le (ENNReal.toReal_mono t.ne e)

end

/-! ## Regularization of the physical small-stress assumption -/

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

def damp (δ z : ℝ) := 1/√(δ+max 0 z)

def SmallLoss (ps : ∀ n,Flow T (k₁ n) M) :=
  ∃ B : ℝ,∀ n,∀ δ : ℝ,0<δ → (∫ t in 0..T,physicalLoss (ps n) (damp δ) t)≤B

theorem SmallLoss.sub (r : SmallLoss ps) (j : ℕ → ℕ) :
    SmallLoss (k₁:=k₁ ∘ j) (fun n => ps (j n)) := by
  obtain ⟨B,h⟩ := r
  exact ⟨B,fun n => h (j n)⟩

theorem damp_ct (i : 0<δ) : Continuous (damp δ) :=
  continuous_const.div (continuous_const.add (continuous_const.max continuous_id)).sqrt
    (fun x => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg i (le_max_left 0 x))).ne')

theorem damp_nn (δ x) : 0≤damp δ x := div_nonneg zero_le_one (Real.sqrt_nonneg _)

def delta (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem delta_pos (n) : 0<delta n := by unfold delta;positivity

theorem damp_mono (x : ℝ) : Monotone (fun n => damp (delta n) x) := by
  intro n m h
  have a := delta_pos m
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg a (le_max_left 0 x)))
  exact Real.sqrt_le_sqrt (add_le_add
    (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl)) le_rfl)

theorem damp_limit (i : 0<x) :
    Tendsto (fun n => damp (delta n) x) atTop (𝓝 ((√x)⁻¹)) := by
  have d : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t := (d.add_const x).sqrt
  rw [zero_add] at t
  simpa only [damp,max_eq_right i.le,one_div] using t.inv₀ (Real.sqrt_pos.mpr i).ne'

theorem Visit.damped (h : Visit z₁ τ μ Y₁ Y₂ σ s D) (i : 0<δ) :
    Integrable (fun x => weightAt μ Y₁ Y₂ (damp δ) s x*square μ Y₁ Y₂ s x) sliceVol := by
  have d : Continuous (weightAt μ Y₁ Y₂ (damp δ) s) :=
    (damp_ct i).comp h.regular.radius_ct
  refine h.basic.1.bdd_mul d.aestronglyMeasurable (c:=1/√δ) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,weightAt,abs_of_nonneg (damp_nn _ _)]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr i)
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (le_max_left _ _)))

end

/-! ## Coercivity and the square-root weight -/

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

open Dissipation.Gradient

def gradient (P₁ P₂ : ℝ → ℝ) (x) := N (deriv P₁ x) (deriv P₂ x)
def smallDensity (P₁ P₂ : ℝ → ℝ) (x) := amplitude P₁ P₂ x*gradient P₁ P₂ x
def quotient (m : ℝ) (P₁ P₂ : ℝ → ℝ) (x) := (amplitude P₁ P₂ x)⁻¹*cost m P₁ P₂ x

theorem gradient_meas (P₁ P₂) : Measurable (gradient P₁ P₂) :=
  ((measurable_deriv _).pow_const _).add ((measurable_deriv _).pow_const _)

theorem grad_nn (P₁ P₂ x) : 0≤gradient P₁ P₂ x := Planar.pos _ _
theorem small_nn (P₁ P₂ x) : 0≤smallDensity P₁ P₂ x :=
  mul_nonneg (Real.sqrt_nonneg _) (grad_nn _ _ _)

theorem rotated_norm (p : 0<N (P₁ x) (P₂ x)) :
    gradient P₁ P₂ x =
    (parallelPart (amplitude P₁ P₂) P₁ P₂ (deriv P₁) (deriv P₂) x)^2+
    (transversePart (amplitude P₁ P₂) P₁ P₂ (deriv P₁) (deriv P₂) x)^2 := by
  unfold gradient N parallelPart transversePart
  linear_combination -((deriv P₁ x)^2+(deriv P₂ x)^2)*(amp_unit p)

theorem grad_estimate (p : 0<N (P₁ x) (P₂ x)) (t : 0<m) :
    mean*rad P₁ P₂ x/m*gradient P₁ P₂ x≤cost m P₁ P₂ x := by
  have r : rad P₁ P₂ x=amplitude P₁ P₂ x^2 :=
    (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have h : mean*rad P₁ P₂ x/m=1/density m (amplitude P₁ P₂) x := by
    rw [density,r,one_div,inv_div]
  rw [h,rotated_norm p,cost,squareCost]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (amp_density p t).le)
  nlinarith only [sq_nonneg (parallelPart (amplitude P₁ P₂) P₁ P₂ (deriv P₁) (deriv P₂) x),
    sq_nonneg (transversePart (amplitude P₁ P₂) P₁ P₂ (deriv P₁) (deriv P₂) x)]

theorem small_estimate (p : 0<N (P₁ x) (P₂ x)) (t : 0<m) (i : m≤B) :
    smallDensity P₁ P₂ x≤(B/mean)*quotient m P₁ P₂ x := by
  have d := amp_pos p
  have w := cycle.mean_pos
  have z := grad_estimate p t
  have r : rad P₁ P₂ x=amplitude P₁ P₂ x^2 :=
    (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  rw [r] at z
  unfold smallDensity quotient
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right i w.le)
    (mul_nonneg (inv_nonneg.mpr d.le) (cost_nn t _ _ _)))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z
    (inv_nonneg.mpr d.le)) (div_nonneg t.le w.le))
  field_simp

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.increasing_budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.damped
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.damp_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.grad_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.small_estimate

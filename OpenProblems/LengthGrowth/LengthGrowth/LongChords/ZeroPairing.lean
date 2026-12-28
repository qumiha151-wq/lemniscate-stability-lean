import LengthGrowth.LongChords.ZeroTesting

/-! # Weak velocity with spatially varying tests -/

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

variable {L : Projection}

variable {H₁ R₁ : ℕ → ℝ → ℝ → ℝ} {m₁ e₀ : ℕ → ℝ}

namespace Tests
variable (z₂ : Tests A B H₁ V)
include z₂

theorem diagonal (a : ∀ n,∀ s∈unitSeg,ArcLimit (R₁ n s) C (e₀ n))
    (b : Tendsto e₀ atTop (𝓝 0)) (k : Tendsto j atTop atTop) (i : s∈unitSeg) :
    Tendsto (fun n => pair (H₁ (j n) s) (R₁ (j n) s) -
      pair (H₁ n (tick n s)) (R₁ (j n) s)) atTop (𝓝 0) := by
  let H (n : ℕ) (x : ℝ) := H₁ (j n) s x-H₁ n (tick n s) x
  have p (n) : ∃ q,Major (A+A) (H n) q := by
    obtain ⟨f,l⟩ := (z₂.finite (j n) _ i).control
    obtain ⟨g,r⟩ := (z₂.finite n _ (tick_in n s)).control
    exact ⟨_,l.sub r⟩
  have c (n) : Continuous (H n) := (z₂.ct _ s i).sub (z₂.ct n _ (tick_in n s))
  have u := vanish_pair (fun n => a (j n) s i) (b.comp k) c p (z₂.two k i)
  apply u.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [pair,H,sub_mul]
  have d := (a (j n) s i).ct
  exact intervalIntegral.integral_sub (((z₂.ct _ _ i).mul d).intervalIntegrable _ _)
    (((z₂.ct _ _ (tick_in n s)).mul d).intervalIntegrable _ _)

theorem passage (a : ∀ n,∀ s∈unitSeg,ArcLimit (R₁ n s) C (e₀ n))
    (b : Tendsto e₀ atTop (𝓝 0)) (l : ∀ n,e₀ n≤1)
    (h : ∀ φ : ℝ → ℝ,Continuous φ → Periodic φ →
      Passage (fun n t => pair φ (R₁ n t)) (fun t => pair φ (W t)))
    (r : ∀ᵐ t ∂clockVol,Phase.Sq 1 (W t)) :
    Passage (fun n t => pair (H₁ n t) (R₁ n t)) (fun t => pair (V t) (W t)) := by
  have y (m k : ℕ) : Passage (fun n t => pair (H₁ m (tick k t)) (R₁ n t))
      (fun t => pair (H₁ m (tick k t)) (W t)) :=
    Passage.step (fun x => h (H₁ m (trim x)) (z₂.ct _ _ (trim_mem _))
      (z₂.finite _ _ (trim_mem _)).periodic) (simpleTime k)
  have u (n m) (s t) (i : s∈unitSeg) (j : t∈unitSeg) :
      |pair (H₁ m t) (R₁ n s)|≤B*√(2*|C|) := by
    have w := z₂.finite m t j
    exact (pair_abs (z₂.ct _ _ j) (a n _ i).ct (fun x _ => w.bound x)).trans
      (mul_le_mul_of_nonneg_left ((a n _ i).total_cap (l n)) ((abs_nonneg _).trans (w.bound 0)))
  apply close_ae (fun n => y n n) (fun _ _ _ i => u _ _ _ _ i (tick_in _ _))
    _ (fun _ _ i => u _ _ _ _ i i) _ (fun _ k _ i => z₂.diagonal a b k i)
  · intro n
    apply (integrable_const (B*√(2*|C|))).mono' _ (on_clock.mono fun s i => by
      rw [Real.norm_eq_abs];exact u _ _ _ _ i i)
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun k => ((y n k).input n).aestronglyMeasurable)
    filter_upwards [on_clock] with s i
    exact pair_l1 (Phase.Sq.of_cont (a _ _ i).ct.continuousOn)
      (fun k => z₂.finite n _ (tick_in k s)) (z₂.finite n _ i) (z₂.fixed_gap n i)
  filter_upwards [on_clock,r] with s i d
  exact pair_l1 d (fun n => z₂.finite n _ (tick_in n s)) (z₂.target s i)
    (z₂.moving _ tendsto_id _ i _ (fun n => tick_in n s) (tick_limit i))
end Tests

end

/-! ## Moving tests for the physical velocity -/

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

variable {H₁ R₁ : ℕ → ℝ → ℝ → ℝ} {m₁ e₀ : ℕ → ℝ}

theorem Limit.moving_tests (e : Limit z₁ τ μ Y₁ Y₂)
    (a : AxisChoice L U (fieldX μ Y₁ Y₂) (fieldY μ Y₁ Y₂))
    (v : Tests A B H₁ V) :
    Passage (fun n t => pair (H₁ n t) (finiteR z₁ L n t))
      (fun t => pair (V t) (regularR τ μ Y₁ Y₂ U t)) := by
  apply v.passage (fun n _ i => finite_limit z₁ L n i) z₁.little z₁.small
    (fun _ h l => (Angular.tested e h l a).toPassage)
  filter_upwards [e.clocks.speed_range,on_clock,e.clocks.supported,e.r_slices a] with s r i t q
  unfold Phase.Sq
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ⟨?_,q.1⟩
  rcases r.1.eq_or_lt with k|k
  · change Integrable (fun x => regularR τ μ Y₁ Y₂ U s x) sliceVol
    simp [regularR,←k]
  obtain ⟨_,_,_,w⟩ := e.active_visit i (t k)
  have m : Measurable (regularR τ μ Y₁ Y₂ U s) :=
    (measurable_const.mul w.regular.radius_ct.measurable).mul (measurable_deriv _)
  apply ((integrable_const (1:ℝ)).add q.1).mono' m.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,Pi.add_apply]
  generalize regularR τ μ Y₁ Y₂ U s x = y
  nlinarith [sq_nonneg (|y|-1),sq_abs y]

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Tests.passage
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.moving_tests

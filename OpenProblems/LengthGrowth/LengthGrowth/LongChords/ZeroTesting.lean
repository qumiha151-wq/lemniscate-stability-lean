import LengthGrowth.LongChords.ZeroGrid

/-! # Simple times and tests of bounded spatial variation -/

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
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open Equation Angular

theorem BV.sq (d : BV A B f) : Phase.Sq 1 f := by
  have p := d.integrable 0 1
  refine ⟨p,(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_⟩
  apply (integrable_const (μ:=sliceVol) (B^2)).mono' (d.measurable.pow_const _).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (d.bound x) _

theorem pair_l1 (b : Phase.Sq 1 q) (p : ∀ n,BV A B (X₀ n)) (e : BV A B f)
    (v : Tendsto (fun n => gap (X₀ n) f) atTop (𝓝 0)) :
    Tendsto (fun n => pair (X₀ n) q) atTop (𝓝 (pair f q)) := by
  have l : 0≤B := (abs_nonneg _).trans (e.bound 0)
  apply Metric.tendsto_nhds.mpr
  intro ε h
  have a : 0≤Phase.normSq 1 q := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  let k := (Phase.normSq 1 q+1)/ε
  have m : 0<k := by unfold k;positivity
  have r : k*ε=Phase.normSq 1 q+1 := div_mul_cancel₀ _ h.ne'
  have w := (v.const_mul (2*B)).const_mul (k^2)
  rw [mul_zero,mul_zero] at w
  filter_upwards [w.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n g
  have i := (p n).sq
  have d := Dissipation.Gradient.sq_sub i e.sq
  have t := Phase.Sq.young zero_lt_one d b m
  have u : Phase.normSq 1 (fun x => X₀ n x-f x)≤2*B*gap (X₀ n) f := by
    rw [Phase.normSq,gap,total,←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one d.2
      (d.1.abs.const_mul _) ?_
    intro x _
    have j := (abs_sub (X₀ n x) (f x)).trans (add_le_add ((p n).bound x) (e.bound x))
    rw [←sq_abs,pow_two,two_mul]
    exact mul_le_mul_of_nonneg_right j (abs_nonneg _)
  have y := mul_le_mul_of_nonneg_left u (sq_nonneg k)
  rw [Real.dist_eq,pair,pair,←intervalIntegral.integral_sub (i.prod b) (e.sq.prod b)]
  simp only [Phase.pair,sub_mul] at t
  apply lt_of_mul_lt_mul_left _ (show 0≤2*k by positivity)
  linarith only [r,g,y,t,a]

end

/-! ## Diagonal limit with an almost everywhere identified test -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open Equation Angular

open Testing
variable {F : ℕ → ℝ → ℝ}
theorem close_ae {F₀ : ℕ → ℕ → ℝ → ℝ} {g₀ : ℕ → ℝ → ℝ}
    (v : ∀ r,Passage (F₀ r) (g₀ r))
    (h : ∀ r n,∀ t∈Icc 0 1,|F₀ r n t|≤B)
    (i : ∀ n,Integrable (F n) clockVol)
    (b : ∀ n,∀ t∈Icc 0 1,|F n t|≤B)
    (c : ∀ᵐ t ∂clockVol,Tendsto (fun r => g₀ r t) atTop (𝓝 (f t)))
    (l : ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∀ t∈Icc 0 1,
      Tendsto (fun r => F (j r) t-F₀ r (j r) t) atTop (𝓝 0)) :
    Passage F f := by
  have d := c
  have m (r) := (v r).output.aestronglyMeasurable
  have a (r) := (v r).bound (h r)
  have o : Integrable f clockVol :=
    (integrable_const B).mono' (aestronglyMeasurable_of_tendsto_ae _ m d) (by
      filter_upwards [d,ae_all_iff.mpr a] with t r h
      exact le_of_tendsto' r.norm h)
  refine ⟨i,o,fun S e => ?_⟩
  have y := tendsto_integral_of_dominated_convergence (μ:=clockVol.restrict S)
    (fun _ => B) (fun r => (m r).restrict) (integrable_const _)
    (fun r => ae_restrict_of_ae (a r)) (ae_restrict_of_ae d)
  apply tendsto_sub_nhds_zero_iff.mp
  apply Testing.diagonal (J:=fun r n =>
    (∫ t in S,F₀ r n t ∂clockVol)-(∫ t in S,g₀ r t ∂clockVol))
    (fun r => tendsto_sub_nhds_zero_iff.mpr ((v r).sets S e))
  intro j g
  have k (r) : Integrable (fun t => F (j r) t-F₀ r (j r) t) (clockVol.restrict S) :=
    ((i _).sub ((v r).input _)).integrableOn
  have z := tendsto_integral_of_dominated_convergence (μ:=clockVol.restrict S)
    (F:=fun r t => F (j r) t-F₀ r (j r) t) (f:=fun _ => 0) (fun _ => B+B)
    (fun r => (k r).aestronglyMeasurable) (integrable_const _)
    (fun r => ae_restrict_of_ae (on_clock.mono fun t p => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (b _ t p) (h _ _ t p))))
    (ae_restrict_of_ae (on_clock.mono (l j g)))
  rw [integral_zero] at z
  have r := z.add (tendsto_sub_nhds_zero_iff.mpr y)
  rw [zero_add] at r
  apply r.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [integral_sub (i _).integrableOn ((v n).input _).integrableOn]
  ring

end

/-! ## Spatially varying tests and simple times -/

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

structure Tests (A B : ℝ) (H₁ : ℕ → ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ) : Prop where
  joint : ∀ n,ContinuousOn (Function.uncurry (H₁ n)) (unitSeg ×ˢ unitSeg)
  ct : ∀ n,∀ s∈unitSeg,Continuous (H₁ n s)
  finite : ∀ n,∀ s∈unitSeg,BV A B (H₁ n s)
  target : ∀ s∈unitSeg,BV A B (V s)
  moving : ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∀ s∈unitSeg,∀ σ : ℕ → ℝ,
    (∀ n,σ n∈unitSeg) → Tendsto σ atTop (𝓝 s) →
    Tendsto (fun n => gap (H₁ (j n) (σ n)) (V s)) atTop (𝓝 0)

def simpleTime (k : ℕ) := (continuous_id.stronglyMeasurable (α:=ℝ)).approx k

def tick (k : ℕ) (s) := trim (simpleTime k s)
theorem tick_in (k s) : tick k s∈unitSeg := trim_mem _

theorem tick_limit (i : s∈unitSeg) : Tendsto (fun n => tick n s) atTop (𝓝 s) := by
  have t : StronglyMeasurable (fun t : ℝ => t) := continuous_id.stronglyMeasurable
  simpa only [trim_eq i] using! trim_ct.continuousAt.tendsto.comp (t.tendsto_approx s)

namespace Tests
variable (z₂ : Tests A B H₁ V)
include z₂

theorem fixed_gap (n) (i : s∈unitSeg) :
    Tendsto (fun k => gap (H₁ n (tick k s)) (H₁ n s)) atTop (𝓝 0) := by
  apply bv_gap (fun k => z₂.finite n _ (tick_in k s)) (z₂.finite n s i)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x r
  exact ((z₂.joint n).continuousWithinAt (x:=(s,x)) ⟨i,Ioc_subset_Icc_self r⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(tick_limit i).prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun k => ⟨tick_in k s,Ioc_subset_Icc_self r⟩⟩)

theorem two (k : Tendsto j atTop atTop) (i : s∈unitSeg) :
    Tendsto (fun n => gap (H₁ (j n) s) (H₁ n (tick n s))) atTop (𝓝 0) := by
  have v := (z₂.moving j k s i _ (fun _ => i) tendsto_const_nhds).add
    (z₂.moving _ tendsto_id s i _ (fun n => tick_in n s) (tick_limit i))
  rw [add_zero] at v
  apply squeeze_zero (fun _ => norm₁_nonneg _) _ v
  intro n
  have a := Trace.triangle (z₂.finite (j n) s i) (z₂.target s i)
    (z₂.finite n _ (tick_in n s))
  simpa only [gap,abs_sub_comm (V s _)] using! a
end Tests

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.pair_l1
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.close_ae
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Tests.two
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Tests.fixed_gap

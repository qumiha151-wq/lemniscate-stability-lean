import LengthGrowth.LongChords.ZeroDistributions

/-! # Absolute continuity of both stress components -/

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

theorem Axis.inc (w : Axis K ε m) (o : a≤b) (p : 0<r) :
    |w.raw b-w.raw a|≤r*(∫ x in a..b,burn w x)+(1/r)*(∫ x in a..b,w.g x) := by
  have c₁ : Continuous (burn w) := w.continuous_cost
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (c₁.intervalIntegrable a b |>.const_mul _)
      (w.cg.intervalIntegrable a b |>.const_mul _)]
  apply by_primitive o ((continuous_const.mul c₁).add
    (continuous_const.mul w.cg)) (fun x _ => w.dw x)
  intro x _
  rw [abs_mul,abs_mul,abs_of_pos (w.pg' x)]
  have g₁ := w.pg' x
  refine (mul_le_of_le_one_right (by positivity) (w.boundN x)).trans ?_
  simp only [Pi.add_apply,Pi.mul_apply]
  rw [show r*burn w x+1/r*w.g x=w.g x*(r*w.f x^2+1/r) by unfold burn;ring]
  apply mul_le_mul_of_nonneg_left _ (w.pg' x).le
  rw [←sub_le_iff_le_add']
  rw [le_div_iff₀ p]
  nlinarith only [sq_nonneg (r*|w.f x|-1),sq_nonneg (r*|w.f x|),sq_abs (w.f x),
    show (r*|w.f x|)^2=r^2*w.f x^2 by rw [mul_pow,sq_abs]]

theorem local_bound (e : Slow (fun n => (w n).raw) f)
    (h : Distribution (fun n => burn (w n)) G j)
    (i : a∈unitSeg) (l : b∈unitSeg) (o : a≤b) (p : 0<r)
    (u : ∀ B : ℝ,C<B → ∀ᶠ n in atTop,(∫ x in a..b,(w n).g x)≤B) :
    |f b-f a| ≤ r*(G b-G a)+(1/r)*C := by
  have s := h.indices.tendsto_atTop
  have d := ((e.uniform.tendsto_at l).comp s).sub ((e.uniform.tendsto_at i).comp s)
  have t := (h.inc a i b l).const_mul r
  have m : Tendsto (fun x : ℝ => r*(G b-G a)+(1/r)*x) (𝓝[>] C)
      (𝓝 (r*(G b-G a)+(1/r)*C)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousWithinAt
  apply ge_of_tendsto m
  filter_upwards [self_mem_nhdsWithin] with B k
  apply le_of_tendsto_of_tendsto d.abs (t.add_const (1/r*B))
  filter_upwards [s.eventually (u B k)] with n u₁
  exact ((w (j n)).inc o p).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left u₁ (by positivity)))

end

/-! ## Spatial absolute continuity without a stress floor -/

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

theorem by_arcs (e : Slow (fun n => (w n).raw) f) (z : ∀ x,g x≤0 → f x=0)
    (u : Continuous g) (v : IntervalIntegrable l volume 0 1)
    (p : ∀ x,0≤l x) (q : ∀ n,(w n).cost≤B)
    (k : ∀ a∈unitSeg,∀ b∈unitSeg,a≤b → (∀ x∈Icc a b,0<g x) →
      ∀ C : ℝ,(∫ x in a..b,l x)<C → ∀ᶠ n in atTop,(∫ x in a..b,(w n).g x)≤C) :
    AbsolutelyContinuousOnInterval f 0 1 := by
  have c₁ (n) : Continuous (burn (w n)) := (w n).continuous_cost
  obtain ⟨j,G,d⟩ := extract_distribution c₁ (fun n => burn_nn (w n)) q
  apply by_distribution d c₁ (fun n => burn_nn (w n)) q
  intro r i
  have t : AbsolutelyContinuousOnInterval (prim l) 0 1 :=
    v.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  refine ⟨fun x => 1/r*prim l x,t.const_mul _,?_⟩
  have m (a) (j : a∈unitSeg) : IntervalIntegrable l volume 0 a :=
    v.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one];exact j)))
  have h (a b) (j : a∈unitSeg) (s : b∈unitSeg) :
      r*G b+1/r*prim l b-(r*G a+1/r*prim l a)=r*(G b-G a)+1/r*(∫ x in a..b,l x) := by
    rw [add_sub_add_comm,←mul_sub,←mul_sub,prim,prim,
      intervalIntegral.integral_interval_sub_left (m _ s) (m _ j)]
  apply cross_zero e.lim u z
  · intro a s b t o
    rw [←sub_nonneg,h a b s t]
    exact add_nonneg (mul_nonneg i.le (sub_nonneg.mpr (d.mono o)))
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg o (fun x _ => p x)))
  intro a s b t o y
  rw [h a b s t]
  exact local_bound e d s t o i (k a s b t o y)

theorem Joined.ac (e : Joined w z₀ m P₁ P₂) (p : 0<m)
    (l : Integrable (fun x => (rad P₁ P₂ x)⁻¹) sliceVol) :
    AbsolutelyContinuousOnInterval P₁ 0 1 ∧ AbsolutelyContinuousOnInterval P₂ 0 1 := by
  have u : Continuous (fun x => N (P₁ x) (P₂ x)) :=
    (e.one.lim.pow 2).add (e.two.lim.pow 2)
  have v : IntervalIntegrable (arclength m P₁ P₂) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (l.const_mul _)
  have t (x) : 0≤arclength m P₁ P₂ x :=
    mul_nonneg (div_nonneg p.le cycle.mean_pos.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  obtain ⟨B,q⟩ := e.mode.bound
  constructor
  · apply by_arcs e.one _ u v t q (fun _ i _ j o h _ k => e.length_bound i j o h k)
    intro x s
    unfold N at s
    nlinarith [sq_nonneg (P₂ x)]
  have g (n) : (z₀ n).cost≤B := by
    rw [Axis.cost,(e.link n).arc,(e.link n).force]
    exact q n
  apply by_arcs e.two _ u v t g
  · intro a i b j o h C k
    simp only [(e.link _).arc]
    exact e.length_bound i j o h k
  intro x s
  unfold N at s
  nlinarith [sq_nonneg (P₁ x)]
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average
namespace Visit
variable (v₁ : Visit z₁ τ μ Y₁ Y₂ σ s D)
include v₁

theorem ac :
    AbsolutelyContinuousOnInterval (fieldX μ Y₁ Y₂ s) 0 1 ∧
      AbsolutelyContinuousOnInterval (fieldY μ Y₁ Y₂ s) 0 1 := by
  obtain ⟨w,z,e,_⟩ := v₁.coupled
  exact e.ac v₁.regular.mass v₁.inverse_square
end Visit

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.inc
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.local_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Visit.ac

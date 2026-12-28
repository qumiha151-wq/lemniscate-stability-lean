import LengthGrowth.LongChords.ZeroVersions

/-! # Integrated dissipation with weights varying along the flow -/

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

variable {H : ℕ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

def item (μ : ℝ → ℝ) (Y₁ Y₂ Q : ℝ → ℝ → ℝ) (s : ℝ) :=
  total (fun x => Q s x*square μ Y₁ Y₂ s x)

def chargeAt (a₁ : SmoothStart p) (q : ℝ → ℝ) (s : ℝ) :=
  total (fun x => q x*fuel a₁ s x)*p.alpha s

structure Payment (z₁ : Cohort ps c) (τ μ : ℝ → ℝ) (Y₁ Y₂ Q : ℝ → ℝ → ℝ)
    (H : ℕ → ℝ → ℝ → ℝ) (J : ℕ → ℝ → ℝ) : Prop where
  integrable : ∀ n,Integrable (J n) clockVol
  good : ∀ᵐ s ∂clockVol,∀ n,0≤J n s ∧ chargeAt (z₁.smooth n) (H n s) s≤J n s
  version : Version τ Q
  slice : ∀ᵐ s ∂clockVol,0<deriv τ s →
    ∀ j : ℕ → ℕ,∀ k : Tendsto j atTop atTop,∀ D,Visit (z₁.sub k) τ μ Y₁ Y₂ (fun _ => s) s D →
      LowerWeight (fun n => H (j n) s) (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) (Q s)

theorem Payment.lower (d : Payment z₁ τ μ Y₁ Y₂ Q H J) (e : Limit z₁ τ μ Y₁ Y₂) :
    LowerClock ps J (gate τ (item μ Y₁ Y₂ Q)) := by
  refine ⟨d.integrable,d.good.mono fun _ p n => (p n).1,
    (d.version.mul e.square_version).integrate,?_,?_⟩
  · filter_upwards [d.slice,e.clocks.supported,ae_restrict_mem measurableSet_Ioc] with s l y t
    unfold gate
    split
    next u =>
      obtain ⟨j,k,D,w⟩ := e.active_visit (Ioc_subset_Icc_self t) (y u)
      rw [item,total,intervalIntegral.integral_of_le zero_le_one]
      exact integral_nonneg_of_ae ((l u j k D w).positive.mono fun x a =>
        mul_nonneg a (cost_nn w.regular.mass _ _ _))
    exact le_rfl
  filter_upwards [d.slice,d.good,ae_restrict_mem measurableSet_Ioc] with s i y t
  unfold gate
  split
  next g =>
    intro j k D h b r
    have v : Visit (z₁.sub k) τ μ Y₁ Y₂ (fun _ => s) s D :=
      ⟨e.sub k,Ioc_subset_Icc_self t,fun _ => Ioc_subset_Icc_self t,tendsto_const_nhds,h⟩
    filter_upwards [v.lower_square (i g j k D v) r] with n h₀
    exact (mul_le_mul_of_nonneg_right h₀.le ((ps (j n)).speed_bounds s).1).trans (y (j n)).2
  exact LowerAt.zero fun n => (y n).1

theorem gate_mul (cl : Clocks ps τ μ) (f : ℝ → ℝ) :
    (fun s => gate τ f s*deriv τ s)=ᵐ[clockVol] fun s => f s*deriv τ s := by
  filter_upwards [cl.speed_range] with s i
  rcases i.1.eq_or_lt with a|a
  · rw [←a,mul_zero,mul_zero]
  rw [gate,if_pos a]

end

/-! ## Integrated form of the weighted square inequality -/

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

variable {H : ℕ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

namespace Payment
variable (d₁ : Payment z₁ τ μ Y₁ Y₂ Q H J) (e : Limit z₁ τ μ Y₁ Y₂)
include d₁ e

theorem bound (i : MeasurableSet S) (b : ∀ n,(∫ s in S,J n s ∂clockVol)≤B) :
    IntegrableOn (fun s => item μ Y₁ Y₂ Q s*deriv τ s) S clockVol ∧
    (∫ s in S,item μ Y₁ Y₂ Q s*deriv τ s ∂clockVol)≤B := by
  obtain ⟨h,k⟩ := (d₁.lower e).transfer e.clocks i b
  have t := ae_restrict_of_ae (s:=S) (gate_mul e.clocks (item μ Y₁ Y₂ Q))
  exact ⟨Integrable.congr h t,(integral_congr_ae t).ge.trans k⟩

theorem lower_bound (i : MeasurableSet S)
    (b : B<(∫ s in S,item μ Y₁ Y₂ Q s*deriv τ s ∂clockVol)) :
    ∀ᶠ n in atTop,B<(∫ s in S,J n s ∂clockVol) := by
  apply (d₁.lower e).lower_bound e.clocks i
  rwa [integral_congr_ae (ae_restrict_of_ae (s:=S) (gate_mul e.clocks (item μ Y₁ Y₂ Q)))]

theorem full (b : ∀ n,(∫ s,J n s ∂clockVol)≤B) :
    Integrable (fun s => item μ Y₁ Y₂ Q s*deriv τ s) clockVol ∧
    (∫ s,item μ Y₁ Y₂ Q s*deriv τ s ∂clockVol)≤B := by
  simpa only [IntegrableOn,Measure.restrict_univ] using
    d₁.bound e MeasurableSet.univ (B:=B) (by simpa only [Measure.restrict_univ] using b)
end Payment

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Payment.lower
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.gate_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Payment.bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Payment.lower_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Payment.full

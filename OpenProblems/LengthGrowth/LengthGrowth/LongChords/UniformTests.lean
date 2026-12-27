import LengthGrowth.LongChords.AngularCancellation

/-! # Uniform closure of force observables -/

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

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

theorem ct_args (u₁ : Batch ps c C) (n : ℕ) (s : ℝ) (a : Continuous A) (b : Continuous φ) :
    Continuous (fun x => A (mark (ps n) ((ps n).phys s) x)*
      φ ((path (u₁.smooth n)).forward ((ps n).phys s) x)) := by
  let t := (ps n).phys s
  have p : Continuous (mark (ps n) t) :=
    ((dataAt (ps n) t).cu).prodMk (((dataAt (ps n) t).cp).prodMk
      (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
  have q : Continuous ((path (u₁.smooth n)).forward t) :=
    ((path (u₁.smooth n)).atTime t).cc.add continuous_const
  exact (a.comp p).mul (b.comp q)

theorem zero : Vanish u₁ (fun _ => 0) := by
  intro φ _ _
  unfold test value prim
  simp only [zero_mul,mul_zero,intervalIntegral.integral_zero]
  exact ⟨fun _ => integrable_zero _ _ _,fun _ _ => by simp⟩

theorem Vanish.add (a : Continuous A) (d : Continuous D₀) (i : Vanish u₁ A) (j : Vanish u₁ D₀) :
    Vanish u₁ (fun z => A z+D₀ z) := by
  intro φ b p
  have e : test u₁ (fun z => A z+D₀ z) φ = fun n t => test u₁ A φ n t+test u₁ D₀ φ n t := by
    funext n t
    let z := dataAt (ps n) ((ps n).phys t)
    have r := z.cr.mul z.df.continuous
    have g := r.mul (ct_args u₁ n t a b)
    have k := r.mul (ct_args u₁ n t d b)
    simp only [test,value,prim,add_mul,mul_add]
    rw [intervalIntegral.integral_add
      (f:=fun x => z.ρ x*z.f x*(A (mark (ps n) ((ps n).phys t) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys t) x)))
      (g:=fun x => z.ρ x*z.f x*(D₀ (mark (ps n) ((ps n).phys t) x)*φ ((path (u₁.smooth n)).forward ((ps n).phys t) x)))
      (g.intervalIntegrable _ _) (k.intervalIntegrable _ _),mul_add]
  rw [e]
  exact (i φ b p).add (j φ b p)

theorem Vanish.mul (i : Vanish u₁ A) (r : ℝ) : Vanish u₁ (fun z => r*A z) := by
  intro φ b p
  have e : test u₁ (fun z => r*A z) φ = test u₁ A (fun t => r*φ t) := by
    funext n t
    simp only [test,mul_assoc,mul_left_comm r]
  rw [e]
  exact i _ (continuous_const.mul b) (fun y => by simp only [p y])

end ForceTest
end Label
end Material
end Recovery

end

/-! ## Uniform limits on the annulus -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable {A D₀ : Mark → ℝ} {φ ψ : ℝ → ℝ}

theorem closure (h : Continuous A) (q : ∀ e : ℝ,0<e →
    ∃ D₀ : Mark → ℝ, Continuous D₀ ∧ Vanish u₁ D₀ ∧ ∀ z∈box c M,|A z-D₀ z|≤e) :
    Vanish u₁ A := by
  intro φ a b
  obtain ⟨K,p,l⟩ := phi_bound a b
  have m := normK_pos T M
  apply stable (test_ing u₁ h a)
  intro δ i
  let d := δ/(normK T M*K+1)
  have s : 0<d := by unfold d;positivity
  obtain ⟨D₀,r,v,w⟩ := q d s
  refine ⟨_,v _ a b,fun n t u => ?_⟩
  have e (z) (j : z∈box c M) (x) : |A z*φ x-D₀ z*φ x|≤d*K := by
    rw [←sub_mul,abs_mul]
    exact mul_le_mul (w z j) (l _) (abs_nonneg _) s.le
  apply (diff_estimate u₁ h r a a (by positivity) e n u).trans
  apply (mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)).trans
  have z : (normK T M*K+1)*d=δ := mul_div_cancel₀ _ (by positivity)
  linarith only [z,s]

end ForceTest
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.Vanish.add
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.Vanish.mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.closure

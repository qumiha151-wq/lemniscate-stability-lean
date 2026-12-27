import LengthGrowth.LongChords.ProjectedWork

/-! # Local convergence on the clock and passage through bounded approximations -/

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

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Testing 
variable {F G : ℕ → ℝ → ℝ} {U V₁ : ℝ → ℝ}

theorem on_clock : ∀ᵐ t ∂clockVol,t∈Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ i => Ioc_subset_Icc_self i

structure Passage (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  input : ∀ n,Integrable (F n) clockVol
  output : Integrable f clockVol
  sets : ∀ S : Set ℝ,MeasurableSet S →
    Tendsto (fun n => ∫ t in S,F n t ∂clockVol) atTop (𝓝 (∫ t in S,f t ∂clockVol))

theorem Passage.congr (a : Passage F f)
    (i : ∀ n,∀ t∈Icc 0 1,F n t=G n t) (j : ∀ᵐ t ∂clockVol,f t=g t) :
    Passage G g := by
  have u (n) : F n=ᵐ[clockVol] G n := on_clock.mono (i n)
  refine ⟨fun n => (a.input n).congr (u n),a.output.congr j,fun S h => ?_⟩
  rw [←integral_congr_ae (ae_restrict_of_ae (s:=S) j)]
  exact (a.sets S h).congr' (Eventually.of_forall fun n =>
    integral_congr_ae (ae_restrict_of_ae (u n)))

theorem Passage.add (a : Passage F f) (b : Passage G g) :
    Passage (fun n t => F n t+G n t) (fun t => f t+g t) := by
  refine ⟨fun n => (a.input n).add (b.input n),a.output.add b.output,fun S i => ?_⟩
  rw [integral_add a.output.integrableOn b.output.integrableOn]
  exact ((a.sets S i).add (b.sets S i)).congr' (Eventually.of_forall fun n =>
    (integral_add (a.input n).integrableOn (b.input n).integrableOn).symm)

theorem Passage.sub (a : Passage F f) (b : Passage G g) :
    Passage (fun n t => F n t-G n t) (fun t => f t-g t) := by
  refine ⟨fun n => (a.input n).sub (b.input n),a.output.sub b.output,fun S i => ?_⟩
  rw [integral_sub a.output.integrableOn b.output.integrableOn]
  exact ((a.sets S i).sub (b.sets S i)).congr' (Eventually.of_forall fun n =>
    (integral_sub (a.input n).integrableOn (b.input n).integrableOn).symm)

theorem Passage.scale (a : Passage F f) (z : ℝ) :
    Passage (fun n t => z*F n t) (fun t => z*f t) := by
  refine ⟨fun n => (a.input n).const_mul _,a.output.const_mul _,fun S i => ?_⟩
  simp only [integral_const_mul]
  exact (a.sets S i).const_mul z

theorem Passage.weak_zero (h : WeakZero F) : Passage F (fun _ => 0) :=
  ⟨h.integ,integrable_zero _ _ _,fun S i => by rw [integral_zero];exact h.sets S i⟩

theorem Passage.mono (a : Passage F f) (b : Passage G g)
    (h : ∀ n,∀ t∈Icc 0 1,F n t≤G n t) : ∀ᵐ t ∂clockVol,f t≤g t := by
  apply compare_local a.output b.output
  intro S i
  apply le_of_tendsto_of_tendsto' (a.sets S i) (b.sets S i)
  intro n
  exact integral_mono_ae (a.input n).integrableOn (b.input n).integrableOn
    (ae_restrict_of_ae (on_clock.mono (h n)))

theorem Passage.fixed (b : ℝ) : Passage (fun _ _ => b) (fun _ => b) :=
  ⟨fun _ => integrable_const _,integrable_const _,fun _ _ => tendsto_const_nhds⟩

theorem Passage.bound (a : Passage F f) (h : ∀ n,∀ t∈Icc 0 1,|F n t|≤B) :
    ∀ᵐ t ∂clockVol,‖f t‖≤B := by
  filter_upwards [(Passage.fixed (-B)).mono a (fun n t i => (abs_le.mp (h n t i)).1),
    a.mono (Passage.fixed B) (fun n t i => (abs_le.mp (h n t i)).2)] with t l u
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨l,u⟩
end Equation
end Material
end Recovery

end

/-! ## A bounded diagonal criterion for all time sets -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Testing 
variable {F G : ℕ → ℝ → ℝ} {U V₁ : ℝ → ℝ}

theorem Passage.close {F₀ : ℕ → ℕ → ℝ → ℝ} {g₀ : ℕ → ℝ → ℝ}
    (v : ∀ r,Passage (F₀ r) (g₀ r))
    (h : ∀ r n,∀ t∈Icc 0 1,|F₀ r n t|≤B)
    (i : ∀ n,Integrable (F n) clockVol)
    (b : ∀ n,∀ t∈Icc 0 1,|F n t|≤B)
    (c : ∀ t∈Icc 0 1,Tendsto (fun r => g₀ r t) atTop (𝓝 (f t)))
    (l : ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∀ t∈Icc 0 1,
      Tendsto (fun r => F (j r) t-F₀ r (j r) t) atTop (𝓝 0)) :
    Passage F f := by
  have d := on_clock.mono c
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
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.on_clock
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.congr
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.add
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.scale
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.weak_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.mono
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.fixed
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.close

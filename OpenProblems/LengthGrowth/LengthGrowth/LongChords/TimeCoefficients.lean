import LengthGrowth.LongChords.StressWork

/-! # Tests depending on time and convergence of products -/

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

variable {L₁ : ℝ → ℕ → ℝ → ℝ} {l₁ : ℝ → ℝ → ℝ}

theorem Passage.indicator (a : Passage F f) {S : Set ℝ} (h : MeasurableSet S) :
    Passage (fun n => S.indicator (F n)) (S.indicator f) := by
  refine ⟨fun n => (a.input n).indicator h,a.output.indicator h,fun s k => ?_⟩
  simp only [integral_indicator h,Measure.restrict_restrict h]
  exact a.sets _ (h.inter k)

theorem Passage.step (p : ∀ x,Passage (L₁ x) (l₁ x)) (u : MeasureTheory.SimpleFunc ℝ ℝ) :
    Passage (fun n t => L₁ (u t) n t) (fun t => l₁ (u t) t) := by
  classical
  let Z (x n) := (u ⁻¹' {x}).indicator (L₁ x n)
  let z (x) := (u ⁻¹' {x}).indicator (l₁ x)
  have a (x) : Passage (Z x) (z x) := (p x).indicator (u.measurableSet_fiber x)
  have b (s : Finset ℝ) :
      Passage (fun n t => ∑ x ∈ s,Z x n t) (fun t => ∑ x ∈ s,z x t) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Passage.fixed 0
    | @insert x s e r =>
      simp only [Finset.sum_insert e]
      exact (a x).add r
  apply (b u.range).congr
  · intro n t _
    rw [Finset.sum_eq_single_of_mem (u t) (u.mem_range_self _)]
    · simp [Z]
    · intro x _ i
      simp [Z,Ne.symm i]
  refine Eventually.of_forall fun t => ?_
  rw [Finset.sum_eq_single_of_mem (u t) (u.mem_range_self _)]
  · simp [z]
  · intro x _ i
    simp [z,Ne.symm i]

theorem Passage.adapt (p : ∀ x,Passage (L₁ x) (l₁ x))
    (h : ∀ x n,∀ t∈Icc 0 1,|L₁ x n t|≤B)
    (i : ∀ n,Integrable (F n) clockVol)
    (b : ∀ n,∀ t∈Icc 0 1,|F n t|≤B)
    (d : ∀ t∈Icc 0 1,∀ x : ℕ → ℝ,Tendsto x atTop (𝓝 t) →
      Tendsto (fun n => l₁ (x n) t) atTop (𝓝 (f t)))
    (y : ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∀ t∈Icc 0 1,
      ∀ x : ℕ → ℝ,Tendsto x atTop (𝓝 t) →
      Tendsto (fun r => F (j r) t-L₁ (x r) (j r) t) atTop (𝓝 0)) :
    Passage F f := by
  have m : StronglyMeasurable (fun t : ℝ => t) := continuous_id.stronglyMeasurable
  exact Passage.close (fun r => Passage.step p (m.approx r))
    (fun _ _ _ => h _ _ _) i b (fun t k => d t k _ (m.tendsto_approx t))
    (fun j z t k => y j z t k _ (m.tendsto_approx t))
end Equation
end Material
end Recovery

end

/-! ## Converging coefficients with a uniform bound -/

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

def Limited (F : ℕ → ℝ → ℝ) := ∃ B : ℝ,0≤B ∧ ∀ n,∀ t∈Icc 0 1,|F n t|≤B

structure Coefficient (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  source : ∀ n,ContinuousOn (G n) (Icc 0 1)
  target : ContinuousOn g (Icc 0 1)
  bounded : Limited G
  limit : ∀ t∈Icc 0 1,Tendsto (fun n => G n t) atTop (𝓝 (g t))

structure Transfer (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop extends Passage F f where
  bounded : Limited F

theorem Limited.mul (a : Limited G) (b : Limited F) : Limited (fun n t => G n t*F n t) := by
  obtain ⟨A,h,i⟩ := a
  obtain ⟨B,l,k⟩ := b
  refine ⟨A*B,by positivity,fun n t p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (i n t p) (k n t p) (abs_nonneg _) h

theorem Coefficient.mul (a : Coefficient G g) (b : Coefficient F f) :
    Coefficient (fun n t => G n t*F n t) (fun t => g t*f t) :=
  ⟨fun n => (a.source n).mul (b.source n),a.target.mul b.target,a.bounded.mul b.bounded,
    fun t i => (a.limit t i).mul (b.limit t i)⟩

theorem Coefficient.fixed (a : ℝ) : Coefficient (fun _ _ => a) (fun _ => a) :=
  ⟨fun _ => continuousOn_const,continuousOn_const,
    ⟨|a|,abs_nonneg _,fun _ _ _ => le_rfl⟩,fun _ _ => tendsto_const_nhds⟩

theorem squeeze_mul {u v : ℕ → ℝ} (t : Tendsto u atTop (𝓝 0)) (p : ∀ n,|v n|≤B) :
    Tendsto (fun n => u n*v n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have r := t.abs.mul_const B
  rw [abs_zero,zero_mul] at r
  apply squeeze_zero (fun _ => abs_nonneg _) _ r
  intro n
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (p n) (abs_nonneg _)

theorem bounded_product (a : ∀ n,ContinuousOn (G n) (Icc 0 1))
    (b : Limited G) (p : ∀ n,Integrable (F n) clockVol) :
    ∀ n,Integrable (fun t => G n t*F n t) clockVol := by
  obtain ⟨B,_,l⟩ := b
  intro n
  apply (p n).bdd_mul ((a n).mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc)
    (c:=B)
  exact on_clock.mono fun t i => by rw [Real.norm_eq_abs];exact l n t i
end Equation
end Material
end Recovery

end

/-! ## Products with the inverse mass and other converging coefficients -/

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

theorem Transfer.congr (a : Transfer F f)
    (i : ∀ n,∀ t∈Icc 0 1,F n t=G n t) (j : ∀ᵐ t ∂clockVol,f t=g t) :
    Transfer G g := by
  obtain ⟨B,p,k⟩ := a.bounded
  exact ⟨a.toPassage.congr i j,⟨B,p,fun n t v => (i n t v) ▸ k n t v⟩⟩

theorem Transfer.add (a : Transfer F f) (b : Transfer G g) :
    Transfer (fun n t => F n t+G n t) (fun t => f t+g t) := by
  obtain ⟨A,h,i⟩ := a.bounded
  obtain ⟨B,l,k⟩ := b.bounded
  exact ⟨a.toPassage.add b.toPassage,⟨A+B,add_nonneg h l,
    fun n t p => (abs_add_le _ _).trans (add_le_add (i n t p) (k n t p))⟩⟩

theorem Transfer.sub (a : Transfer F f) (b : Transfer G g) :
    Transfer (fun n t => F n t-G n t) (fun t => f t-g t) := by
  obtain ⟨A,h,i⟩ := a.bounded
  obtain ⟨B,l,k⟩ := b.bounded
  exact ⟨a.toPassage.sub b.toPassage,⟨A+B,add_nonneg h l,
    fun n t p => (abs_sub _ _).trans (add_le_add (i n t p) (k n t p))⟩⟩

theorem Transfer.multiply (a : Transfer F f) (b : Coefficient G g) :
    Transfer (fun n t => G n t*F n t) (fun t => g t*f t) := by
  refine ⟨?_,b.bounded.mul a.bounded⟩
  obtain ⟨A,h,i⟩ := a.bounded
  obtain ⟨B,p,k⟩ := b.bounded
  have v (x) := a.toPassage.scale (g (trim x))
  have u (x) : |g (trim x)|≤B := le_of_tendsto' (b.limit (trim x) (trim_mem x)).abs
    (fun n => k n _ (trim_mem x))
  have c := b.target.comp_continuous trim_ct trim_mem
  have r (t) (l : t∈Icc 0 1) (x : ℕ → ℝ) (d : Tendsto x atTop (𝓝 t)) :
      Tendsto (fun n => g (trim (x n))) atTop (𝓝 (g t)) := by
    simpa only [Function.comp_def,trim_eq l] using (c.tendsto t).comp d
  apply Passage.adapt v (B:=B*A) _ (bounded_product b.source b.bounded a.input) _
    (fun t l x d => (r t l x d).mul_const (f t))
  · intro j q t l x d
    have z := ((b.limit t l).comp q).sub (r t l x d)
    rw [sub_self] at z
    simp only [←sub_mul]
    exact squeeze_mul z (fun n => i (j n) t l)
  · intro x n t e
    rw [abs_mul]
    exact mul_le_mul (u x) (i n t e) (abs_nonneg _) p
  intro n t e
  rw [abs_mul]
  exact mul_le_mul (k n t e) (i n t e) (abs_nonneg _) p

theorem Transfer.scale (a : Transfer F f) (r : ℝ) :
    Transfer (fun n t => r*F n t) (fun t => r*f t) :=
  a.multiply (Coefficient.fixed r)
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.indicator
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.step
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Passage.adapt
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Limited.mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Coefficient.mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Coefficient.fixed
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.squeeze_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.bounded_product
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Transfer.congr
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Transfer.add
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Transfer.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Transfer.multiply
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.Transfer.scale

import LengthGrowth.LongChords.CubicCancellation

/-! # Weak integration against simple and strongly measurable tests -/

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

namespace Testing
open Phase.Time Evolution.IntervalTests
variable {S : Set ℝ} {A₀ B₀ : ℕ → ℝ → ℝ} {E₀ : Type*}

structure WeakZero (A₀ : ℕ → ℝ → ℝ) : Prop where
  integ : ∀ n,Integrable (A₀ n) clockVol
  sets : ∀ s : Set ℝ,MeasurableSet s →
    Tendsto (fun n => ∫ t in s,A₀ n t ∂clockVol) atTop (𝓝 0)

theorem of_primitive (i : ∀ n,ContinuousOn (A₀ n) (Icc 0 1))
    (b : ∀ n,∀ t∈Icc 0 1,|A₀ n t|≤C)
    (m : ∀ x∈Icc 0 1,Tendsto (fun n => prim (A₀ n) x) atTop (𝓝 0)) : WeakZero A₀ := by
  have r (n) := square_bound ((i n).intervalIntegrable_of_Icc zero_le_one)
    (C:=C) ((ae_restrict_mem measurableSet_Ioc).mono (fun t h => b n t (Ioc_subset_Icc_self h)))
  refine ⟨fun n => (r n).1.1.1,?_⟩
  intro s hs
  let g := s.indicator (fun _ => (1:ℝ))
  have u : Phase.Sq 1 g := by
    have a : IntervalIntegrable g volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ((integrable_const _).indicator hs)
    apply (square_bound a (C:=1) _).1
    exact Eventually.of_forall fun x => by by_cases h : x∈s <;> simp [g,h]
  have z : Phase.Sq 1 (fun _ => 0) := ⟨intervalIntegrable_const,intervalIntegrable_const⟩
  have l := weak_intervals (w:=embed 1 (fun _ => 0)) (fun n => (r n).2) (by
    intro x j
    rw [integral_embed z j,prim,intervalIntegral.integral_zero]
    exact (m x j).congr' (Eventually.of_forall fun n => (integral_embed (r n).1 j).symm))
    (embed 1 g)
  simp only [embed_product u z,mul_zero,integral_zero] at l
  apply l.congr'
  filter_upwards with n
  rw [embed_product u (r n).1,←integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by by_cases h : t∈s <;> simp [g,h]

end Testing
end Material
end Recovery

end

/-! ## Measurable selection among finitely many tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Testing
open Phase.Time Evolution.IntervalTests
variable {S : Set ℝ} {A₀ B₀ : ℕ → ℝ → ℝ} {E₀ : Type*}

theorem WeakZero.add (a : WeakZero A₀) (b : WeakZero B₀) :
    WeakZero (fun n x => A₀ n x+B₀ n x) := by
  refine ⟨fun n => (a.integ n).add (b.integ n),fun s h => ?_⟩
  have r := (a.sets s h).add (b.sets s h)
  rw [zero_add] at r
  exact r.congr' (Eventually.of_forall fun n =>
    (integral_add (a.integ n).integrableOn (b.integ n).integrableOn).symm)

theorem WeakZero.indicator (a : WeakZero A₀) (h : MeasurableSet S) :
    WeakZero (fun n => S.indicator (A₀ n)) := by
  refine ⟨fun n => (a.integ n).indicator h,fun s k => ?_⟩
  simp only [integral_indicator h,Measure.restrict_restrict h]
  exact a.sets _ (h.inter k)

open scoped MeasureTheory
variable {L₀ : E₀ → ℕ → ℝ → ℝ}

theorem step (u : MeasureTheory.SimpleFunc ℝ E₀) (h : ∀ z,WeakZero (L₀ z)) :
    WeakZero (fun n t => L₀ (u t) n t) := by
  classical
  let R := fun z n => (u ⁻¹' {z}).indicator (L₀ z n)
  have a (z) : WeakZero (R z) := (h z).indicator (u.measurableSet_fiber z)
  have b (s : Finset E₀) : WeakZero (fun n t => ∑ z ∈ s,R z n t) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun _ => integrable_zero _ _ _,fun s _ => by simp⟩
    | @insert z s e r =>
      simp only [Finset.sum_insert e]
      exact (a z).add r
  have l : (fun n t => L₀ (u t) n t)=(fun n t => ∑ z ∈ u.range,R z n t) := by
    funext n t
    rw [Finset.sum_eq_single_of_mem (u t) (u.mem_range_self _)]
    · simp [R]
    · intro z _ i
      simp [R,Ne.symm i]
  rw [l]
  exact b _

end Testing
end Material
end Recovery

end

/-! ## Passing to measurable test fields along a diagonal -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Testing
open Phase.Time Evolution.IntervalTests
variable {S : Set ℝ} {A₀ B₀ : ℕ → ℝ → ℝ} {E₀ : Type*}

theorem diagonal {I : ℕ → ℝ} {J : ℕ → ℕ → ℝ}
    (fixed : ∀ k,Tendsto (J k) atTop (𝓝 0))
    (vary : ∀ j : ℕ → ℕ,Tendsto j atTop atTop →
      Tendsto (fun k => I (j k)-J k (j k)) atTop (𝓝 0)) :
    Tendsto I atTop (𝓝 0) := by
  by_contra e
  obtain ⟨s,h,d⟩ := not_tendsto_iff_exists_frequently_notMem.mp e
  have u : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (k : ℕ) : ∃ n,k≤n ∧ dist (J k n) 0<1/((k:ℝ)+1) ∧ I n∉s :=
    ((eventually_ge_atTop k).and_frequently
      ((Metric.tendsto_nhds.mp (fixed k) _ (by positivity : 0<1/((k:ℝ)+1))).and_frequently d)).exists
  choose j a b c using pick
  have v : Tendsto (fun k => J k (j k)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => (b k).le) u)
  have t := (vary j (tendsto_atTop_mono a tendsto_id)).add v
  simp only [sub_add_cancel,zero_add] at t
  obtain ⟨k,l⟩ := (t.eventually h).exists
  exact c k l

variable [TopologicalSpace E₀] {L₀ : E₀ → ℕ → ℝ → ℝ} {U : ℝ → E₀}

theorem adapt (m : StronglyMeasurable U) (a : ∀ n,Integrable (A₀ n) clockVol)
    (h : ∀ z,WeakZero (L₀ z))
    (b : ∀ n,∀ t∈Icc 0 1,∀ z,|A₀ n t-L₀ z n t|≤C)
    (l : ∀ t∈Icc 0 1,∀ j : ℕ → ℕ,Tendsto j atTop atTop →
      ∀ V : ℕ → E₀,Tendsto V atTop (𝓝 (U t)) →
        Tendsto (fun k => A₀ (j k) t-L₀ (V k) (j k) t) atTop (𝓝 0)) : WeakZero A₀ := by
  refine ⟨a,fun s hs => ?_⟩
  let B₀ (k n : ℕ) (t : ℝ) := L₀ (m.approx k t) n t
  have t₀ (k) : WeakZero (B₀ k) := step (m.approx k) h
  apply diagonal (J:=fun k n => ∫ t in s,B₀ k n t ∂clockVol) (fun k => (t₀ k).sets _ hs)
  intro j f
  have i (k) : Integrable (fun t => A₀ (j k) t-B₀ k (j k) t) (clockVol.restrict s) :=
    ((a _).sub ((t₀ k).integ _)).integrableOn
  have r : ∀ᵐ t ∂clockVol.restrict s,t∈Icc (0:ℝ) 1 :=
    ae_restrict_of_ae ((ae_restrict_mem measurableSet_Ioc).mono (fun _ v => Ioc_subset_Icc_self v))
  have d := tendsto_integral_of_dominated_convergence
    (F:=fun k t => A₀ (j k) t-B₀ k (j k) t) (f:=fun _ => (0:ℝ))
    (fun _ => C) (fun k => (i k).aestronglyMeasurable) (integrable_const _)
    (fun k => r.mono fun t p => by rw [Real.norm_eq_abs];exact b _ t p _)
    (r.mono fun t p => l t p j f _ (m.tendsto_approx t))
  rw [integral_zero] at d
  exact d.congr' (Eventually.of_forall fun k =>
    integral_sub (a _).integrableOn ((t₀ k).integ _).integrableOn)

end Testing
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.of_primitive
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.step
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.adapt

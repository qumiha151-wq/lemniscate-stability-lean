import LengthGrowth.LongChords.WeakTesting

/-! # Adaptive tests for the recovered pair of stress components -/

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

variable [MetricSpace E₀] {U₀ : ℕ → ℝ → E₀} {V₀ : ℝ → E₀}
variable {L₀ : E₀ → ℕ → ℝ → ℝ}

/-- For a uniform family of tests, varying the test field is permitted
where the weight supports convergence. -/
theorem vary (m : StronglyMeasurable V₀)
    (a : ∀ n,Integrable (fun t => L₀ (U₀ n t) n t) clockVol)
    (h : ∀ z,WeakZero (L₀ z))
    (b : ∀ n,∀ t∈Icc 0 1,∀ z,|L₀ (U₀ n t) n t-L₀ z n t|≤C)
    (l : ∀ n,∀ t∈Icc 0 1,∀ z,
      (L₀ (U₀ n t) n t-L₀ z n t)^2≤B₀ n t)
    (q : ∀ z,∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧
      ∀ n,∀ t∈Icc 0 1,∀ x y,dist x z<δ → dist y z<δ → |L₀ x n t-L₀ y n t|<ε)
    (v : ∀ t∈Icc 0 1,Tendsto (fun n => B₀ n t*dist (U₀ n t) (V₀ t)^2) atTop (𝓝 0)) :
    WeakZero (fun n t => L₀ (U₀ n t) n t) := by
  apply adapt m a h b
  intro t i j f V e
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_order.mpr
  refine ⟨fun _ r => Eventually.of_forall (fun _ => r.trans_le (abs_nonneg _)),?_⟩
  intro ε p
  obtain ⟨δ,d,k⟩ := q (V₀ t) ε p
  filter_upwards [Metric.tendsto_nhds.mp e δ d,
    ((v t i).comp f).eventually (gt_mem_nhds (by positivity : 0<ε^2*δ^2))] with n x y
  by_cases z : dist (U₀ (j n) t) (V₀ t)<δ
  · exact k _ _ i _ _ z x
  by_contra! w
  apply y.not_ge
  apply mul_le_mul _ (pow_le_pow_left₀ d.le (le_of_not_gt z) 2) (sq_nonneg _)
    ((sq_nonneg _).trans (l _ _ i (V n)))
  exact (pow_le_pow_left₀ p.le w 2).trans (by simp only [Function.comp_apply,sq_abs];exact l _ _ i _)

end Testing
end Material
end Recovery

end

/-! ## Varying the test with the recovered stress pair -/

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

open Label Label.Geometry
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}
  {P : ℝ} {u₁ : Batch ps c C}

abbrev PairField := Field × Field

def stressField (u₁ : Batch ps c C) (n : ℕ) (t : ℝ) : PairField :=
  (finite (values ps (u₁.raw first)) n t,finite (values ps (u₁.raw second)) n t)

variable (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
include v₁

theorem stress_convergence : ∃ Z : ℝ → PairField,StronglyMeasurable Z ∧
    ∀ t∈Icc (0:ℝ) 1,Tendsto (fun n => (ps n).alpha t*dist (stressField u₁ n t) (Z t)^2)
      atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := paired_fields u₁.high (u₁.co first) (u₁.co second) u₁.enough
    v₁.one v₁.two v₁.clock u₁.pair (u₁.raw_ct first) (u₁.raw_ct second)
  refine ⟨fun t => (recovered ps (recoveredX m₁ Y₁ Y₂) t,recovered ps (recoveredY m₁ Y₁ Y₂) t),a.strong.prodMk b.strong,?_⟩
  intro t i
  have e := a.observe.convergence t
  have f := b.observe.convergence t
  have r := e.add f
  rw [add_zero] at r
  apply squeeze_zero (fun n => mul_nonneg ((ps n).speed_bounds t).1 (sq_nonneg _)) _ r
  intro n
  rw [stressField,Prod.dist_eq]
  simp only [weights,trim_eq i,←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((ps n).speed_bounds t).1
  rcases le_total (dist (finite (values ps (u₁.raw first)) n t)
    (recovered ps (recoveredX m₁ Y₁ Y₂) t)) (dist (finite (values ps (u₁.raw second)) n t)
    (recovered ps (recoveredY m₁ Y₁ Y₂) t)) with j|j
  · rw [max_eq_right j]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left j]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Testing
end Material
end Recovery

end

/-! ## Uniform closure and varying directions -/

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

theorem stable (i : ∀ n,Integrable (A₀ n) clockVol)
    (a : ∀ δ : ℝ,0<δ → ∃ B₀ : ℕ → ℝ → ℝ, WeakZero B₀ ∧
      ∀ n,∀ s∈Icc (0:ℝ) 1,|A₀ n s - B₀ n s|≤δ) : WeakZero A₀ := by
  refine ⟨i,fun s h => ?_⟩
  choose B₁ r v using fun k : ℕ => a (1/(k+1:ℝ)) (by positivity)
  apply diagonal (J:=fun k n => ∫ t in s,B₁ k n t ∂clockVol) (fun k => (r k).sets _ h)
  intro j _
  have f (k) : Integrable (fun t => A₀ (j k) t-B₁ k (j k) t) (clockVol.restrict s) :=
    ((i _).sub ((r k).integ _)).integrableOn
  have l : ∀ᵐ t ∂clockVol.restrict s,t∈Icc (0:ℝ) 1 :=
    ae_restrict_of_ae ((ae_restrict_mem measurableSet_Ioc).mono (fun _ y => Ioc_subset_Icc_self y))
  have d := tendsto_integral_of_dominated_convergence
    (F:=fun k t => A₀ (j k) t-B₁ k (j k) t) (f:=fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun k => (f k).aestronglyMeasurable) (integrable_const _)
    (fun k => l.mono fun t p => by
      rw [Real.norm_eq_abs]
      exact (v k _ _ p).trans (div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))))
    (l.mono fun t p => by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact
        (squeeze_zero (fun _ => abs_nonneg _) (fun k => v k _ _ p) tendsto_one_div_add_atTop_nhds_zero_nat))
  rw [integral_zero] at d
  exact d.congr' (Eventually.of_forall fun k =>
    integral_sub (i _).integrableOn ((r k).integ _).integrableOn)

open Label Label.Geometry
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}
  {P : ℝ} {u₁ : Batch ps c C}

theorem stress_test (v₁ : Profile u₁ P τ m₁ Y₁ Y₂)
    {L₀ : PairField → ℕ → ℝ → ℝ}
    (a : ∀ n,Integrable (fun t => L₀ (stressField u₁ n t) n t) clockVol)
    (h : ∀ z,WeakZero (L₀ z))
    (b : ∀ n,∀ t∈Icc 0 1,∀ z,|L₀ (stressField u₁ n t) n t-L₀ z n t|≤D)
    (l : ∀ n,∀ t∈Icc 0 1,∀ z,
      (L₀ (stressField u₁ n t) n t-L₀ z n t)^2≤E*(ps n).alpha t)
    (q : ∀ z,∀ ε : ℝ,0<ε → ∃ δ : ℝ,0<δ ∧
      ∀ n,∀ t∈Icc 0 1,∀ x y,dist x z<δ → dist y z<δ → |L₀ x n t-L₀ y n t|<ε) :
    WeakZero (fun n t => L₀ (stressField u₁ n t) n t) := by
  obtain ⟨Z,m,i⟩ := stress_convergence v₁
  apply vary m a h b l q
  intro t r
  simpa only [mul_assoc,mul_zero] using (i t r).const_mul E

end Testing
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.vary
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.stress_convergence
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.stable
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.stress_test

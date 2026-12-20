import SolitonClassification.Reflection.FixedShooting

/-! # Substitution at a moving argument with only local smoothness -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

open Family.Pointwise

variable {X Z E G : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → G} {a : Z} {x : Z → C(X,E)}

theorem post_near (p : ∀ z : X, ∀ᶠ v in 𝓝 (x a z), ContDiffAt ℝ ∞ f v)
    (h : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ x u) :
    ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ (fun y => post f (x y)) u ∧
      ∀ z : X, post f (x u) z=f (x u z) := by
  let U := interior {v | ContDiffAt ℝ ∞ f v}
  have s : ContDiffOn ℝ ∞ f U := by
    intro y e
    have g : ContDiffAt ℝ ∞ f y := interior_subset e
    exact g.contDiffWithinAt
  have d : x a∈domain X U := by
    rintro _ ⟨z,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (p z)
  have c := (domain_open isOpen_interior).mem_nhds d
  filter_upwards [h,h.self_of_nhds.continuousAt.eventually c] with v k b
  exact ⟨((smooth isOpen_interior s).contDiffAt
    ((domain_open isOpen_interior).mem_nhds b)).comp v k,post_apply s.continuousOn b⟩

theorem substitute {y : Z → Data E} (h : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ y u)
    {p : E → Prop} (b : ∀ᶠ v in 𝓝 (y a ⊤), ContDiffAt ℝ ∞ f v ∧ p v) :
    ∃ (N : ℕ) (g : Z → Data G), ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ g u ∧
      ∀ n : Index, (N:Index)≤n → g u n=f (y u n) ∧ p (y u n) := by
  obtain ⟨N,k⟩ := Shooting.tail (((y a).continuous.tendsto _).eventually b.eventually_nhds)
  let ρ : Data Index := ⟨fun n => max (N:Index) n,continuous_const.max continuous_id'⟩
  let L : Data E →L[ℝ] Data E := ContinuousMap.compCLM ℝ E ρ
  have w : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ (L ∘ y) u :=
    h.mono fun _ z => L.contDiff.contDiffAt.comp _ z
  have q (n : Index) : ∀ᶠ v in 𝓝 ((L ∘ y) a n), ContDiffAt ℝ ∞ f v ∧ p v :=
    k (ρ n) (le_max_left _ _)
  have t := post_near (fun n => (q n).mono fun _ i => i.1) w
  have d : (L ∘ y) a∈domain Index (interior {v | p v}) := by
    rintro _ ⟨n,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr ((q n).mono fun _ j => j.2)
  have c := (domain_open isOpen_interior).mem_nhds d
  refine ⟨N,fun u => post f ((L ∘ y) u),?_⟩
  filter_upwards [t,w.self_of_nhds.continuousAt.eventually c] with u v e
  refine ⟨v.1,fun n j => ?_⟩
  have z : (L ∘ y) u n=y u n := congrArg (fun i => y u i) (max_eq_right j)
  rw [v.2,z]
  exact ⟨rfl,z ▸ (show p ((L ∘ y) u n) from interior_subset (e (mem_range_self n)))⟩

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.post_near
#print axioms ClosedSimilarity.Limits.Selected.Family.substitute

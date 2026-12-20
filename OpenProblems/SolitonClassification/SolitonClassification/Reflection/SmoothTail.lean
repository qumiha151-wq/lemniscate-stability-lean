import SolitonClassification.Reflection.LocalOperator

/-! # One smooth implicit map solves every sufficiently fast problem and the limit problem -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Sampler
variable (b : Sampler V E)

open Family.Pointwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × E)} {F : P × E → V}

variable [CompleteSpace P] {b : Sampler V E} {p : P} {x : E} {z : ℝ → E}

theorem Solves.smooth_tail (r : b.Solves F U ⊤ p x z)
    (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) {a : Input P E}
    (h : ∀ t, a.1 (⊤,t)=p) (j : ∀ t, a.2 (⊤,t)=x) :
    ∃ (N : ℕ) (S : Input P E → Path E), ∀ᶠ v in 𝓝 a,
      ContDiffAt ℝ ∞ S v ∧ ∀ n : Index, (N:Index)≤n → ∀ q y,
        (∀ t : Interval, v.1 (n,t)=q) → (∀ t : Interval, v.2 (n,t)=y) →
        b.Solves F U n q y (slice (S v) n) := by
  obtain ⟨G,_,g⟩ := r.operator i s
  let w (k : ℕ) : Input P E := (early k (r.center.1-a.1),early k (r.center.2-a.2))
  have t : Tendsto w atTop (𝓝 (r.center-a)) := by
    apply Tendsto.prodMk_nhds
    · apply early_limit
      intro t
      rw [ContinuousMap.sub_apply,h];exact sub_self _
    apply early_limit
    intro t
    rw [ContinuousMap.sub_apply,r.top s.continuousOn,j,sub_self]
  have k := t.const_add a
  rw [add_sub_cancel] at k
  obtain ⟨N,u⟩ := (k.eventually g.eventually_nhds).exists
  refine ⟨N,fun v => G (v+w N),?_⟩
  have d : ContDiff ℝ ∞ (fun v => v+w N) := contDiff_id.add contDiff_const
  filter_upwards [(d.continuous.tendsto a).eventually u] with v y
  refine ⟨y.1.comp v d.contDiffAt,fun n l q f m o => ?_⟩
  apply b.solves_of_equation s.continuousOn y.2.1 y.2.2
  · intro t
    change v.1 (n,t)+early N (r.center.1-a.1) (n,t)=q
    rw [early_zero _ _ _ l,m,add_zero]
  intro t
  change v.2 (n,t)+early N (r.center.2-a.2) (n,t)=f
  rw [early_zero _ _ _ l,o,add_zero]

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.smooth_tail

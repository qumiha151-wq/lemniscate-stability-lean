import SolitonClassification.Reflection.TurnExpansion

/-! # Solving for an arbitrary sequence of scaled turns near a simple level -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

theorem level_roots {A : Heights} {a : ℝ} {T : Data ℝ}
    (s : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ A t)
    (l : ∀ᶠ t in 𝓝 a, A t ⊤=angle t)
    (i : 0<a) (d : deriv angle a≠0) (e : angle a=T ⊤) :
    ∃ (u : Data ℝ) (r : ℝ), 0<r ∧ u ⊤=a ∧
      ∀ᶠ j : ℕ in atTop, A (u j) j=T j ∧
        ∀ y∈Metric.ball a r, A y j=T j → u j=y := by
  let F (p : ℝ × ℝ) := A p.2
  have g : ∀ᶠ p in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ F p := by
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),a)).eventually s] with p h
    exact h.comp p contDiffAt_snd
  have w : Shooting.slope F 0 a ⊤≠0 := Shooting.simple g.self_of_nhds l
    (angle_d i).differentiableAt.hasDerivAt d
  obtain ⟨N,G,r,c,b,k,q,o⟩ := Shooting.fixed g w (l.self_of_nhds.trans e)
  refine ⟨G 0,r,b,q,?_⟩
  filter_upwards [eventually_ge_atTop N] with j h
  have v := o.self_of_nhds.2 j (by exact_mod_cast h)
  exact ⟨v.equation,fun _ y f => v.unique k y f⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.level_roots

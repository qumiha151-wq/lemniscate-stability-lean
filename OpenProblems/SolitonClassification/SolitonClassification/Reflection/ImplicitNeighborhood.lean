import SolitonClassification.Reflection.PointwiseSmooth

/-! # Smoothness on a common neighborhood from the implicit function at each solution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def RegularAt (f : P × E → E) (v : P × E) :=
  ContDiffAt ℝ ∞ f v ∧ (fderiv ℝ f v ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible

theorem local_graph {f : P × E → E} {a : P} {z : E}
    (h : RegularAt f (a,z)) :
    ∃ g : P → E, g a=z ∧ ContDiffAt ℝ ∞ g a ∧
      (∀ᶠ x in 𝓝 a, f (x,g x)=f (a,z)) ∧
      (∀ᶠ u in 𝓝 (a,z), f u=f (a,z) ↔ g u.1=u.2) := by
  have i : (∞:ℕ∞ω)≠0 := by simp
  exact ⟨h.1.implicitFunction i h.2,h.1.implicitFunction_apply_self i h.2,
    h.1.contDiffAt_implicitFunction i h.2,h.1.eventually_apply_implicitFunction i h.2,
    h.1.eventually_apply_eq_iff_implicitFunction i h.2⟩

theorem implicit_near {f : P × E → E} {a : P} {z : E}
    (h : ∀ᶠ v in 𝓝 (a,z), RegularAt f v) :
    ∃ g : P → E, g a=z ∧
      (∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g x ∧ f (x,g x)=f (a,z)) ∧
      (∀ᶠ u in 𝓝 (a,z), f u=f (a,z) ↔ g u.1=u.2) := by
  obtain ⟨g,e,d,s,t⟩ := local_graph h.self_of_nhds
  have j : Tendsto (fun x => (x,g x)) (𝓝 a) (𝓝 (a,z)) := by
    rw [←e];exact tendsto_id.prodMk_nhds d.continuousAt
  refine ⟨g,e,?_,t⟩
  filter_upwards [s,j.eventually h,j.eventually t.eventually_nhds] with x b c k
  obtain ⟨G,y,m,r,_⟩ := local_graph c
  have u : Tendsto (fun w => (w,G w)) (𝓝 x) (𝓝 (x,g x)) := by
    rw [←y];exact tendsto_id.prodMk_nhds m.continuousAt
  refine ⟨m.congr_of_eventuallyEq ?_,b⟩
  filter_upwards [r,u.eventually k] with w p q
  exact q.mp (p.trans b)

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.local_graph
#print axioms ClosedSimilarity.Limits.Selected.Family.implicit_near

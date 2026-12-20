import SolitonClassification.Reflection.TruncatedPath

/-! # A solution map on a neighborhood of an averaged reference with nonzero finite residuals -/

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
    (r : b.Solves F U ⊤ p x z) (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U)

include i s

theorem Solves.operator (r : b.Solves F U ⊤ p x z) :
    ∃ S : Input P E → Path E, S r.center=r.reference ∧
      ∀ᶠ a in 𝓝 r.center, ContDiffAt ℝ ∞ S a ∧
        arguments (a,S a)∈Family.Pointwise.domain Domain U ∧ b.equation F (a,S a)=0 := by
  obtain ⟨S,f,g,_⟩ := implicit_near (b.nearby i s r.admissible)
  have k : Tendsto (fun a => (a,S a)) (𝓝 r.center) (𝓝 (r.center,r.reference)) := by
    rw [←f]
    exact tendsto_id.prodMk_nhds g.self_of_nhds.1.continuousAt
  have v := ((arguments (P:=P) (E:=E)).continuous.tendsto _).comp k
  refine ⟨S,f,?_⟩
  filter_upwards [g,v.eventually ((domain_open i).mem_nhds r.admissible)] with a h u
  exact ⟨h.1,u,h.2.trans r.center_eq⟩


end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.operator

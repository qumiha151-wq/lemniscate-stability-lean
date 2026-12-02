import SolitonClassification.PhysicalInfiniteScalarWinding
import SolitonClassification.OrdinaryScalarWindingGerms

noncomputable section
universe u
open Complex Set Filter Metric
open scoped Topology
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.CurvatureContinuation ClosedSimilarity.AlgebraicContinuation

/-- Any continuation of the certified two-crossing profile on a covering over
the complement of a closed discrete set has an infinite orbit of actual scalar germs. -/
theorem exists_two_crossing_solution_infinite_scalar_germs :
    ∃P:Seed,DoublePointEvolution P ∧ ¬AlgebraicTrace P.I.k ∧
      ∀{B:Set ℂ},IsClosed B → IsDiscrete B → ∀{E:Type u} [TopologicalSpace E],∀C:PhysicalGermCover P.I.k B E,
        ∃x∈B,(∃r:ℝ,0<r ∧ ∀z∈ball x r,z≠x → z∉B) ∧
          ∀R:ℝ,0<R → (∀z∈ball x R,z≠x → z∉B) → C.InfiniteScalarWinding 1 P.b x R := by
  obtain ⟨P,ev,tr⟩:=exists_transcendental_two_crossing_solution
  refine ⟨P,ev,tr,?_⟩
  intro B closed disc E inst C
  obtain ⟨c,_,_,hk,_,law⟩:=P.exists_frenet_data
  obtain ⟨p,hp⟩:=c.exists_centered_profile_with_curvature 1 P.b 0 0 law
  have eq:p.k=P.I.k := hp.trans hk
  let seed:PhysicalGermCover p.k B E := eq.symm ▸ C
  obtain ⟨x,hx,radius,winding⟩:=PhysicalGermCover.infinite_scalar_winding p c.period_pos (eq ▸ tr) closed
    (discrete_ball disc) seed
  exact ⟨x,hx,radius,fun R hr free=>(C.winding_cast eq.symm 1 P.b x R).mp (winding R hr free)⟩

#print axioms exists_two_crossing_solution_infinite_scalar_germs
end SolitonClassification.Rotating.IntegerTarget.Physical


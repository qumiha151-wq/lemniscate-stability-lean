import SolitonClassification.ContinuationWinding
import SolitonClassification.ContinuationGerms

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature

/-- The ordinary curvature germs actually attained in the component of
the initial sheet. Other components of the covering may carry arbitrary
values. -/
def accessibleGerms {E:Type*} [TopologicalSpace E] {B:Set ℂ} (p:E→(Bᶜ:Set ℂ))
    (hp:Continuous p) (value:E→ℂ) (origin:E) : GermFamily where
  admits x f := MeromorphicNFAt f x ∧ ∃e:E,Joined origin e ∧ (p e:ℂ)=x ∧
    value=ᶠ[𝓝 e] fun h=>f (p h)
  congr {x f g} ad eq := by
    obtain ⟨nf,e,re,proj,rep⟩:=ad
    have tp : Tendsto (fun v:E=>(p v:ℂ)) (𝓝 e) (𝓝 x) := by
      rw [←proj]
      exact (continuous_subtype_val.comp hp).continuousAt.tendsto
    exact ⟨(meromorphicNFAt_congr eq).mp nf,e,re,proj,rep.trans (tp.eventually eq)⟩
  normal := fun h=>h.1

/-- An isolated puncture has finite local monodromy if the endpoints of
the explicitly defined lifts of its successive winding loops form a finite
set for each accessible starting point. The bound can vary by orbit. -/
def FiniteLocalWinding {E:Type*} [TopologicalSpace E] {B:Set ℂ} (p:E→(Bᶜ:Set ℂ))
    (origin:E) : Prop :=
  ∀x∈B,∃r:ℝ,0<r ∧ (∀z∈ball x r,z≠x → z∉B) ∧
    ∀e:E,Joined origin e → (p e:ℂ)∈ball x r →
      (windingEnds (fun u=>(p u:ℂ)) x (p e) e).Finite

theorem finiteLocalWinding_of_finite_fibers {E:Type*} [TopologicalSpace E] {B:Set ℂ}
    {p:E→(Bᶜ:Set ℂ)} (discrete:∀x∈B,∃r:ℝ,0<r ∧ ∀z∈ball x r,z≠x → z∉B)
    (fibers:∀y:ℂ,((fun u:E=>(p u:ℂ)) ⁻¹' {y}).Finite) (origin:E) : FiniteLocalWinding p origin := by
  intro x hx
  obtain ⟨r,rp,only⟩:=discrete x hx
  exact ⟨r,rp,only,fun e _ _=>finite_windingEnds_of_finite_fiber (fibers (p e)) x e⟩

#print axioms finiteLocalWinding_of_finite_fibers
end ClosedSimilarity.CurvatureContinuation

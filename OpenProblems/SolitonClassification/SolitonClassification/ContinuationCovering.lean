import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation

/-- A genuine topological covering with local meromorphic representatives
over the complex plane has a global single-valued representative of every
initial germ. The global lift itself is also returned. -/
theorem global_from_cover {E:Type*} [TopologicalSpace E] {p:E→ℂ} (cover:IsCoveringMap p)
    (value:E→ℂ) (charts:∀e:E,∃f:ℂ→ℂ,MeromorphicNFAt f (p e) ∧
      value=ᶠ[𝓝 e] (fun q=>f (p q))) (e₀:E) :
    ∃ (S:C(ℂ,E)) (G:ℂ→ℂ), S (p e₀)=e₀ ∧ (∀z,p (S z)=z) ∧
      (∀z,MeromorphicNFAt G z) ∧
      ∀f:ℂ→ℂ,(value=ᶠ[𝓝 e₀] fun q=>f (p q)) → G=ᶠ[𝓝 (p e₀)] f := by
  obtain ⟨S,⟨start,map_eq⟩,_⟩ :=
    cover.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) (p e₀) e₀ rfl
  have proj (z:ℂ) : p (S z)=z := congrFun map_eq z
  let G (z:ℂ) := value (S z)
  have transfer {z:ℂ} {f:ℂ→ℂ} (h:value=ᶠ[𝓝 (S z)] fun e=>f (p e)) : G=ᶠ[𝓝 z] f := by
    filter_upwards [S.continuous.continuousAt.tendsto.eventually h] with y hy
    simpa only [proj] using hy
  refine ⟨S,G,start,proj,?_,?_⟩
  · intro z
    obtain ⟨f,mf,eq⟩ := charts (S z)
    rw [proj] at mf
    exact (meromorphicNFAt_congr (transfer eq)).mpr mf
  · intro f eq
    apply transfer
    simpa only [start] using eq

#print axioms global_from_cover
end ClosedSimilarity.CurvatureContinuation

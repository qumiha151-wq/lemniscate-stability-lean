import SolitonClassification.ContinuationGermFamily
import SolitonClassification.ContinuationCovering
import Mathlib.Topology.Sheaves.EtaleSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter TopCat TopologicalSpace CategoryTheory Opposite Function
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation

/-- The complete local lists of ordinary scalar representatives give a
genuine topological covering of the plane. Injectivity here is proved by
the meromorphic identity principle, not imposed on the local lists. -/
theorem GermFamily.covering (A:GermFamily) (disks:A.hasUniformDisks) :
    IsCoveringMap (TopCat.Presheaf.EtaleSpace.base (F:=A.presheaf)) := by
  apply TopCat.Presheaf.EtaleSpace.isCoveringMap_base
  intro x
  obtain ⟨r,rp,continues⟩ := disks x
  let U:Opens Plane := ⟨Metric.ball x r,Metric.isOpen_ball⟩
  refine ⟨U,Metric.mem_ball_self rp,?_⟩
  intro y hy
  constructor
  · intro s t eq
    have same := (A.same_germ_iff s t hy hy).mp eq
    have all := normalized_identity_on (U:=(U:Set ℂ)) (convex_ball x r).isPreconnected
      (f:=onOpen s.1) (g:=onOpen t.1) (fun z hz=>A.normal (s.2 z hz))
      (fun z hz=>A.normal (t.2 z hz)) hy same
    apply Subtype.ext
    funext z
    simpa only [onOpen_of_mem _ z.2] using all z.2
  · intro v
    obtain ⟨V,hV,t,hg⟩ := A.presheaf.exists_germ_eq v
    obtain ⟨F,good,eq⟩ := continues y hy (onOpen t.1) (t.2 y hV)
    let s:A.Section U := A.sectionOf good
    refine ⟨s,?_⟩
    rw [←hg]
    apply (A.same_germ_iff s t hy hV).mpr
    exact (onOpen_global U F hy).trans eq.symm

/-- Evaluate a germ by the well-defined central value of a normalized
ordinary section. -/
def GermFamily.value (A:GermFamily) (e:A.presheaf.EtaleSpace) : ℂ :=
  TopCat.stalkToFiber A.predicate e.base e.germ

theorem GermFamily.section_rep {A:GermFamily} {e:A.presheaf.EtaleSpace}
    {U:Opens Plane} (p:e.base∈U) (s:A.Section U)
    (he:A.presheaf.germ U e.base p s=e.germ) :
    A.value=ᶠ[𝓝 e] fun t=>onOpen s.1 t.base := by
  filter_upwards [e.eventually_nhds p s he] with t ht
  obtain ⟨q,eq⟩ := ht
  change TopCat.stalkToFiber A.predicate t.base t.germ=_
  rw [eq,TopCat.stalkToFiber_germ,onOpen_of_mem _ q]

theorem GermFamily.value_has_charts (A:GermFamily) (e:A.presheaf.EtaleSpace) :
    ∃f:ℂ→ℂ,MeromorphicNFAt f e.base ∧ A.value=ᶠ[𝓝 e] fun t=>f t.base := by
  obtain ⟨U,hU,s,hs⟩ := A.presheaf.exists_germ_eq e.germ
  exact ⟨onOpen s.1,A.normal (s.2 e.base hU),A.section_rep hU s hs⟩

/-- A common-disk atlas of admissible normalized germs on the entire
plane gives an actual normalized global representative of each admissible
initial germ. -/
theorem GermFamily.global_representative (A:GermFamily) (disks:A.hasUniformDisks)
    {x:ℂ} {f:ℂ→ℂ} (hx:A.admits x f) :
    ∃G:ℂ→ℂ,(∀z,MeromorphicNFAt G z) ∧ G=ᶠ[𝓝 x] f := by
  obtain ⟨r,rp,cont⟩ := disks x
  let U:Opens Plane := ⟨Metric.ball x r,Metric.isOpen_ball⟩
  have xin : x∈U := Metric.mem_ball_self rp
  obtain ⟨F,ok,initial⟩ := cont x xin f hx
  let s:A.Section U := A.sectionOf ok
  let e:A.presheaf.EtaleSpace := ⟨x,A.presheaf.germ U x xin s⟩
  obtain ⟨_,G,_,_,nf,rep⟩ := global_from_cover (A.covering disks) A.value A.value_has_charts e
  have atStart := rep (onOpen s.1) (A.section_rep xin s rfl)
  exact ⟨G,nf,atStart.trans ((onOpen_global U F xin).trans initial.symm)⟩

#print axioms GermFamily.covering
#print axioms GermFamily.global_representative
end ClosedSimilarity.CurvatureContinuation

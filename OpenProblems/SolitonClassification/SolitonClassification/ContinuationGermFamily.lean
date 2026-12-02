import SolitonClassification.ContinuationGerms
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter TopCat TopologicalSpace CategoryTheory Opposite
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation

abbrev Plane := TopCat.of ℂ



open Classical in
def onOpen {U:Opens Plane} (f:U→ℂ) (z:ℂ) : ℂ :=
  if h:z∈U then f ⟨z,h⟩ else 0

theorem onOpen_of_mem {U:Opens Plane} (f:U→ℂ) {z:ℂ} (hz:z∈U) :
    onOpen f z=f ⟨z,hz⟩ := dif_pos hz

theorem onOpen_restrict {U V:Opens Plane} (i:U⟶V) (f:V→ℂ) {z:ℂ} (hz:z∈U) :
    onOpen (fun t:U=>f ⟨t.1,i.le t.2⟩)=ᶠ[𝓝 z] onOpen f := by
  filter_upwards [U.isOpen.mem_nhds hz] with w hw
  rw [onOpen_of_mem _ hw,onOpen_of_mem _ (i.le hw)]

theorem onOpen_global (U:Opens Plane) (f:ℂ→ℂ) {z:ℂ} (hz:z∈U) :
    onOpen (fun t:U=>f t)=ᶠ[𝓝 z] f := by
  filter_upwards [U.isOpen.mem_nhds hz] with w hw using onOpen_of_mem _ hw

def GermFamily.predicate (A:GermFamily) : @TopCat.LocalPredicate Plane (fun _=>ℂ) where
  pred {U} f := ∀z:ℂ,z∈U → A.admits z (onOpen f)
  res {U V} i f hf z hz := A.congr (hf z (i.le hz)) (onOpen_restrict i f hz).symm
  locality {U} f h z hz := by
    obtain ⟨V,hv,i,localok⟩ := h ⟨z,hz⟩
    exact A.congr (localok z hv) (onOpen_restrict i f hv)

abbrev GermFamily.presheaf (A:GermFamily) : Plane.Presheaf (Type 0) :=
  (TopCat.subsheafToTypes A.predicate).presheaf

abbrev GermFamily.Section (A:GermFamily) (U:Opens Plane) := A.presheaf.obj (op U)

def GermFamily.sectionOf (A:GermFamily) {U:Opens Plane} {f:ℂ→ℂ}
    (af:∀z∈U,A.admits z f) : A.Section U :=
  ⟨fun z=>f z,fun z hz=>A.congr (af z hz) (onOpen_global U f hz).symm⟩

theorem GermFamily.same_germ_iff (A:GermFamily) {U V:Opens Plane} (s:A.Section U) (t:A.Section V)
    {x:ℂ} (hx:x∈U) (hy:x∈V) :
    A.presheaf.germ U x hx s=A.presheaf.germ V x hy t ↔ onOpen s.1=ᶠ[𝓝 x] onOpen t.1 := by
  constructor
  · intro e
    obtain ⟨W,hw,i,j,matchSections⟩ := A.presheaf.germ_eq x hx hy s t e
    filter_upwards [W.isOpen.mem_nhds hw] with z hz
    rw [onOpen_of_mem _ (i.le hz),onOpen_of_mem _ (j.le hz)]
    exact congrArg (fun v:A.Section W=>v.1 ⟨z,hz⟩) matchSections
  · intro e
    have nu : ∀ᶠ z in 𝓝 x,z∈U := U.isOpen.mem_nhds hx
    have nv : ∀ᶠ z in 𝓝 x,z∈V := V.isOpen.mem_nhds hy
    obtain ⟨W,sub,opW,hw⟩ := mem_nhds_iff.mp (e.and (nu.and nv))
    let W':Opens Plane := ⟨W,opW⟩
    let i:W'⟶U := homOfLE (fun _ hz=>(sub hz).2.1)
    let j:W'⟶V := homOfLE (fun _ hz=>(sub hz).2.2)
    have st : A.presheaf.map i.op s=A.presheaf.map j.op t := by
      apply Subtype.ext
      funext z
      exact (onOpen_of_mem s.1 (i.le z.2)).symm.trans
        ((sub z.2).1.trans (onOpen_of_mem t.1 (j.le z.2)))
    rw [←A.presheaf.germ_res_apply i x hw s,←A.presheaf.germ_res_apply j x hw t,st]



#print axioms GermFamily.same_germ_iff
end ClosedSimilarity.CurvatureContinuation

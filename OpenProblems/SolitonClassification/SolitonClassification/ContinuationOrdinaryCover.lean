import SolitonClassification.ContinuationGerms
import SolitonClassification.ContinuationCovering

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Metric
open scoped Topology Classical
namespace ClosedSimilarity.CurvatureContinuation

/-- Ordinary continuation charts of a genuine covering yield common disks
for every branch, by lifting a disk through the prescribed starting sheet.
The covering may have infinitely many sheets. -/
theorem regular_disks_from_cover {A:GermFamily} {B:Set ℂ} (closed:IsClosed B)
    {E:Type*} [TopologicalSpace E] {p:E→(Bᶜ:Set ℂ)} (cover:IsCoveringMap p)
    (value:E→ℂ) (origin:E)
    (localChart:∀e:E,Joined origin e → ∃g:ℂ→ℂ,A.admits (p e:ℂ) g ∧
      value=ᶠ[𝓝 e] (fun h=>g (p h)))
    (realised:∀x:ℂ,x∉B → ∀g:ℂ→ℂ,A.admits x g → ∃e:E,Joined origin e ∧ (p e:ℂ)=x ∧
      value=ᶠ[𝓝 e] (fun h=>g (p h))) :
    ∀x∉B, ∃r:ℝ,0<r ∧ (∀z∈ball x r,z∉B) ∧
      ∀y∈ball x r,∀f:ℂ→ℂ,A.admits y f → ∃G:ℂ→ℂ,(∀z∈ball x r,A.admits z G) ∧ f=ᶠ[𝓝 y] G := by
  intro x hx
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds hx)
  let U:=ball x r
  have ou : IsOpen U := isOpen_ball
  let : ContractibleSpace U := (convex_ball x r).contractibleSpace ⟨x,mem_ball_self rp⟩
  let : LocallyPathConnectedSpace U := ou.locallyPathConnectedSpace
  let incl : C(U,(Bᶜ:Set ℂ)) := ⟨fun z=>⟨z,inside z.2⟩,continuous_subtype_val.subtype_mk _⟩
  refine ⟨r,rp,fun _ hz=>inside hz,?_⟩
  intro y hy f af
  obtain ⟨e,reached,proj,atStart⟩ := realised y (inside hy) f af
  let y₀:U := ⟨y,hy⟩
  have pe : p e=incl y₀ := Subtype.ext proj
  obtain ⟨S,⟨start,right⟩,_⟩ := cover.existsUnique_continuousMap_lifts incl y₀ e pe
  have base (t:U) : (p (S t):ℂ)=(t:ℂ) := congrArg Subtype.val (congrFun right t)
  let G (s:ℂ) := if h:s∈U then value (S ⟨s,h⟩) else 0
  have read (z:U) {g:ℂ→ℂ} (chart:value=ᶠ[𝓝 (S z)] fun h=>g (p h)) :
      G=ᶠ[𝓝 (z:ℂ)] g := by
    rw [←ou.isOpenEmbedding_subtypeVal.map_nhds_eq z]
    change ∀ᶠ (t : U) in 𝓝 z,G (t:ℂ)=g (t:ℂ)
    filter_upwards [S.continuous.continuousAt.tendsto.eventually chart] with t ht
    simpa only [G,dif_pos t.2,base] using ht
  refine ⟨G,?_,(read y₀ (by simpa only [start] using atStart)).symm⟩
  intro z hz
  let t:U:=⟨z,hz⟩
  have linked : Joined e (S t) := by
    rw [←start]
    exact (PathConnectedSpace.joined y₀ t).map S.continuous
  obtain ⟨g,ag,chart⟩:=localChart (S t) (reached.trans linked)
  rw [base] at ag
  exact A.congr ag (read t chart).symm

#print axioms regular_disks_from_cover
end ClosedSimilarity.CurvatureContinuation

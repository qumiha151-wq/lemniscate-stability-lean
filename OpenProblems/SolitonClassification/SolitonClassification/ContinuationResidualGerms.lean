import SolitonClassification.MeromorphicOrdinaryPole
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Topology.Connected.PathConnected

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function
open scoped Topology unitInterval
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature

theorem residual_congr {f g:ℂ→ℂ} (a b:ℂ) {x:ℂ} (eq:f=ᶠ[𝓝 x] g) :
    ordinaryResidual a b f=ᶠ[𝓝 x] ordinaryResidual a b g := by
  filter_upwards [eq,eq.deriv,eq.deriv.deriv,eq.deriv.deriv.deriv,eq.deriv.deriv.deriv.deriv]
    with z e0 e1 e2 e3 e4
  simp only [ordinaryResidual,ordinaryQuadratic,ordinaryQuartic,e0,e1,e2,e3,e4]

def Vanishes (f:ℂ→ℂ) (x:ℂ) := f=ᶠ[𝓝[≠] x] fun _=>0

theorem vanishes_locally_constant {f:ℂ→ℂ} {x:ℂ} (mf:MeromorphicAt f x) :
    ∀ᶠ y in 𝓝 x,Vanishes f y ↔ Vanishes f x := by
  rw [←nhdsNE_sup_pure x,eventually_sup]
  refine ⟨?_,by simp⟩
  rcases mf.eventually_eq_zero_or_eventually_ne_zero with zero|nonzero
  · have near := eventually_nhdsNE_eventually_nhds_iff.mpr zero
    filter_upwards [near] with y yg
    exact ⟨fun _=>zero,fun _=>yg.filter_mono nhdsWithin_le_nhds⟩
  · have near := eventually_nhdsNE_eventually_nhds_iff.mpr nonzero
    have opposite {w:ℂ} (nz:∀ᶠ y in 𝓝[≠] w,f y≠0) : ¬Vanishes f w := by
      intro zero
      obtain ⟨t,ne,eq⟩:=(nz.and zero).exists
      exact ne eq
    filter_upwards [near] with y yg
    exact iff_of_false (opposite (yg.filter_mono nhdsWithin_le_nhds)) (opposite nonzero)

def Follows {E:Type*} [TopologicalSpace E] (p:E→ℂ) (v:E→ℂ) (a b:ℂ) (e:E) : Prop :=
  ∃g:ℂ→ℂ,MeromorphicNFAt g (p e) ∧ (v=ᶠ[𝓝 e] fun w=>g (p w)) ∧
    Vanishes (ordinaryResidual a b g) (p e)

/-- For a locally represented scalar field over an open projection the
similarity ODE propagates throughout the component of the initial germ.
Only a single sheet needs to satisfy the equation at the outset. -/
theorem follows_on_component {E:Type*} [TopologicalSpace E] (p:E→ℂ)
    (hp:Continuous p) (op:IsOpenMap p) (v:E→ℂ) (a b:ℂ) (e₀:E)
    (loc:∀e:E,Joined e₀ e → ∃g:ℂ→ℂ,MeromorphicNFAt g (p e) ∧ v=ᶠ[𝓝 e] fun h=>g (p h))
    (initial:Follows p v a b e₀) {e:E} (re:Joined e₀ e) : Follows p v a b e := by
  have localIff (h:E) {g:ℂ→ℂ} (nf:MeromorphicNFAt g (p h))
      (chart:v=ᶠ[𝓝 h] fun u=>g (p u)) :
      Follows p v a b h ↔ Vanishes (ordinaryResidual a b g) (p h) := by
    constructor
    · rintro ⟨k,_,ek,law⟩
      have same:k=ᶠ[𝓝 (p h)] g := by
        rw [←op.map_nhds_eq (hp.continuousAt (x:=h))]
        exact ek.symm.trans chart
      exact ((residual_congr a b same).filter_mono nhdsWithin_le_nhds).symm.trans law
    · exact fun law=>⟨g,nf,chart,law⟩
  have stable (h:E) (rh:Joined e₀ h) : ∀ᶠ u in 𝓝 h,Follows p v a b u ↔ Follows p v a b h := by
    obtain ⟨g,nf,chart⟩:=loc h rh
    have mr : MeromorphicAt (ordinaryResidual a b g) (p h) := by
      have mg:=nf.meromorphicAt
      unfold ordinaryResidual ordinaryQuadratic ordinaryQuartic
      fun_prop (disch := assumption)
    have regular : ∀ᶠ y in 𝓝 (p h),MeromorphicNFAt g y := by
      rw [←nhdsNE_sup_pure (p h),eventually_sup]
      exact ⟨nf.meromorphicAt.eventually_analyticAt.mono (fun _ a=>a.meromorphicNFAt),by simpa using nf⟩
    filter_upwards [chart.eventuallyEq_nhds,hp.continuousAt.tendsto.eventually regular,
      hp.continuousAt.tendsto.eventually (vanishes_locally_constant mr)] with u eu nu ef
    exact (localIff u nu eu).trans (ef.trans (localIff h nf chart).symm)
  obtain ⟨γ⟩:=re
  let S:Set unitInterval:={t | Follows p v a b (γ t)}
  have neig (t:unitInterval) : ∀ᶠ u in 𝓝 t,u∈S ↔ t∈S := by
    have joined:Joined e₀ (γ t) := by
      let segment : Path (0:unitInterval) t :=
        ⟨⟨fun u=>u*t,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩
      simpa only [γ.source] using (show Joined (γ 0) (γ t) from ⟨segment.map γ.continuous⟩)
    exact γ.continuous.continuousAt.tendsto.eventually (stable (γ t) joined)
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (neig t).mono (fun u hu h=>ht (hu.mp h))
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (neig t).mono (fun u hu=>hu.mpr ht)
  have zero : (0:unitInterval)∈S := by simpa only [S,Set.mem_ofPred_eq,γ.source] using initial
  rcases isClopen_iff.mp cl with empty|full
  · simp [empty] at zero
  · have one:(1:unitInterval)∈S := full ▸ mem_univ _
    simpa only [S,Set.mem_ofPred_eq,γ.target] using one

#print axioms follows_on_component
end ClosedSimilarity.CurvatureContinuation

import SolitonClassification.StripBoundaryGluing

noncomputable section
open Complex ComplexConjugate Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

theorem boundaryGerm_conj {f:ℂ→ℂ} {k:ℝ→ℝ} {H:ℝ} (hp:0<H) (r:Represents k H f) {z:ℂ}
    (germ:BoundaryGerm f H (conj z)) : BoundaryGerm f H z := by
  obtain ⟨U,g,op,hz,nf,eq⟩:=germ
  have symm:=strip_conj hp r.normal (by simpa using r.axis 0) r.trace
  refine ⟨conj ⁻¹' U,conjugateTrace g,op.preimage continuous_conj,hz,
    fun t ht=>conjugateTrace_normal (nf ht),?_⟩
  intro t ht
  have stripC : conj t∈strip H := by simpa [strip] using ht.2
  have same:=eq ⟨ht.1,stripC⟩
  change conj (g (conj t))=f t
  rw [same,symm t ht.2,conj_conj]

/-- For boundary points, ruling out a normalized chart also rules out every
ordinary meromorphic germ that agrees with the original function from inside. -/
theorem boundaryGerm_of_meromorphicAt {f g:ℂ→ℂ} {H:ℝ} {z:ℂ} (outside:z∉strip H)
    (mer:MeromorphicAt g z) (eq:g=ᶠ[𝓝[strip H] z] f) : BoundaryGerm f H z := by
  let G:=toMeromorphicNFAt g z
  have ng : MeromorphicNFAt G z := meromorphicNFAt_toMeromorphicNFAt
  have mnear : ∀ᶠ t in 𝓝[≠] z,AnalyticAt ℂ G t := ng.meromorphicAt.eventually_analyticAt
  have normal : ∀ᶠ t in 𝓝 z,MeromorphicNFAt G t := by
    filter_upwards [eventually_nhdsWithin_iff.mp mnear] with t h
    by_cases tz:t=z
    · simpa [tz] using ng
    · exact (h tz).meromorphicNFAt
  have sub : strip H⊆{z}ᶜ := fun t ht e=>outside (e ▸ ht)
  have eq0 : G=ᶠ[𝓝[strip H] z] f :=
    (mer.eq_nhdsNE_toMeromorphicNFAt.symm.filter_mono (nhdsWithin_mono _ sub)).trans eq
  have near := normal.and (eventually_nhdsWithin_iff.mp eq0)
  obtain ⟨V,hV,op,hz⟩:=mem_nhds_iff.mp near
  exact ⟨V,G,op,hz,fun t ht=>(hV ht).1,fun t ht=>(hV ht.1).2 ht.2⟩

/-- At finite maximal symmetric width, some upper boundary point in a single
period and its complex conjugate both obstruct any compatible meromorphic germ. -/
theorem maximal_strip_boundary {k:ℝ→ℝ} {L:ℝ} (lp:0<L) (period:Function.Periodic k L)
    (ne:(widths k).Nonempty) (bd:BddAbove (widths k)) :
    ∃(f:ℂ→ℂ) (t:ℝ),Represents k (sSup (widths k)) f ∧ t∈Icc 0 L ∧
      ∀z:ℂ,z=⟨t,sSup (widths k)⟩ ∨ z=⟨t,-sSup (widths k)⟩ →
        ¬∃g:ℂ→ℂ,MeromorphicAt g z ∧ g=ᶠ[𝓝[strip (sSup (widths k))] z] f := by
  let H:=sSup (widths k)
  obtain ⟨hp,f,rep⟩:=maximal_strip_attained ne bd
  have bad : ∃t∈Icc 0 L,¬BoundaryGerm f H ⟨t,H⟩ := by
    by_contra! all
    obtain ⟨d,dp,dh,charts⟩:=uniform_boundary_boxes hp lp rep period all
    obtain ⟨F,hf⟩:=widen_from_boxes rep dp dh charts
    have wide : H+d∈widths k := ⟨add_pos hp dp,F,hf⟩
    have : H+d≤H := le_csSup bd wide
    linarith
  obtain ⟨t,ht,no⟩:=bad
  refine ⟨f,t,rep,ht,?_⟩
  rintro z (rfl|rfl) ⟨g,mg,eq⟩
  · apply no
    exact boundaryGerm_of_meromorphicAt (by simp [strip,H,abs_of_pos hp]) mg eq
  · apply no
    apply boundaryGerm_conj hp rep
    exact boundaryGerm_of_meromorphicAt (by simp [strip,H,abs_of_pos hp]) mg eq

/-- The same boundary pair obstructs every representative of the maximal
strip trace, since all representatives agree throughout its interior. -/
theorem maximal_strip_boundary_for_all {k:ℝ→ℝ} {L:ℝ} (lp:0<L) (period:Function.Periodic k L)
    (ne:(widths k).Nonempty) (bd:BddAbove (widths k)) :
    ∃t∈Icc 0 L,∀f:ℂ→ℂ,Represents k (sSup (widths k)) f →
      ∀z:ℂ,z=⟨t,sSup (widths k)⟩ ∨ z=⟨t,-sSup (widths k)⟩ →
        ¬∃g:ℂ→ℂ,MeromorphicAt g z ∧ g=ᶠ[𝓝[strip (sSup (widths k))] z] f := by
  obtain ⟨F,t,rep,ht,bad⟩:=maximal_strip_boundary lp period ne bd
  have positive := (maximal_strip_attained ne bd).1
  refine ⟨t,ht,fun f rf z hz ext=>?_⟩
  obtain ⟨g,mg,eq⟩:=ext
  apply bad z hz
  exact ⟨g,mg,eq.trans (eventually_mem_nhdsWithin.mono (fun _ h=>rf.unique positive rep h))⟩

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.maximal_strip_boundary
#print axioms ClosedSimilarity.CurvatureStrip.maximal_strip_boundary_for_all

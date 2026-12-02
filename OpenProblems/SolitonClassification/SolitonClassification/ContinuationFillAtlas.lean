import SolitonClassification.ContinuationFullDisk

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Metric
open scoped Topology Classical
namespace ClosedSimilarity.CurvatureContinuation
open RamifiedBounded

/-- At an omitted point add exactly the normalized germs which agree
with an admissible germ at each nearby ordinary point. -/
def GermFamily.fill (A:GermFamily) (B:Set ℂ) : GermFamily where
  admits x f := if x∈B then MeromorphicNFAt f x ∧ ∀ᶠ y in 𝓝[≠] x, A.admits y f
    else A.admits x f
  congr {x f g} ad eq := by
    classical
    split_ifs at ad ⊢ with h
    · refine ⟨(meromorphicNFAt_congr eq).mp ad.1,?_⟩
      filter_upwards [ad.2,eq.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with y ay eg
      exact A.congr ay eg
    · exact A.congr ad eq
  normal {x f} ad := by
    classical
    split_ifs at ad with h
    · exact ad.1
    · exact A.normal ad

theorem GermFamily.fill_ordinary (A:GermFamily) {B:Set ℂ} {x:ℂ} (hx:x∉B) (f:ℂ→ℂ) :
    (A.fill B).admits x f ↔ A.admits x f := by simp [fill,hx]

theorem GermFamily.fill_exceptional (A:GermFamily) {B:Set ℂ} {x:ℂ} (hx:x∈B) (f:ℂ→ℂ) :
    (A.fill B).admits x f ↔ MeromorphicNFAt f x ∧ ∀ᶠ y in 𝓝[≠] x,A.admits y f := by
  simp [fill,hx]

/-- The ordinary disks are disjoint from the exceptional set. Each
exceptional point has a common base disk whose punctured germ family is
exhausted by the stated finite power charts. The number of charts and
their degrees need not be uniformly bounded. -/
structure FinitePowerAtlas (A:GermFamily) (B:Set ℂ) (a b:ℝ) : Prop where
  regular : ∀x∉B, ∃r:ℝ,0<r ∧ (∀z∈ball x r,z∉B) ∧
    ∀y∈ball x r,∀f:ℂ→ℂ,A.admits y f → ∃G:ℂ→ℂ,(∀z∈ball x r,A.admits z G) ∧ f=ᶠ[𝓝 y] G
  exceptional : ∀x∈B, ∃R:ℝ,0<R ∧ (∀z∈ball x R,z≠x → z∉B) ∧
    ∀y∈ball x R,y≠x → ∀f:ℂ→ℂ,A.admits y f →
      ∃S:PowerSheet A a b x R,∃w:ℂ,w∈puncturedDisk S.r ∧ x+w^S.q=y ∧
        S.value=ᶠ[𝓝 w] fun v=>f (x+v^S.q)

theorem PowerSheet.transfer_germ {A a b x R} (S:PowerSheet A a b x R) {G f:ℂ→ℂ}
    (rep:∀w∈puncturedDisk S.r,G (x+w^S.q)=S.value w) {w:ℂ} (hw:w∈puncturedDisk S.r)
    (ef:S.value=ᶠ[𝓝 w] fun v=>f (x+v^S.q)) : f=ᶠ[𝓝 (x+w^S.q)] G := by
  let P (z:ℂ) := x+z^S.q
  have ds : HasStrictDerivAt P (speed S.q w) w := by
    simpa [P,speed] using (hasStrictDerivAt_pow S.q w).const_add x
  have op := ds.map_nhds_eq (speed_ne S.qpos hw.1)
  change f=ᶠ[𝓝 (P w)] G
  rw [←op]
  change ∀ᶠ z in 𝓝 w,f (x+z^S.q)=G (x+z^S.q)
  filter_upwards [ef,eventually_ne_nhds hw.1,continuous_norm.continuousAt.eventually_lt_const hw.2]
    with z eq nz small using eq.symm.trans (rep z ⟨nz,small⟩).symm

theorem FinitePowerAtlas.uniform_disks {A:GermFamily} {B:Set ℂ} {a b:ℝ} (T:FinitePowerAtlas A B a b)
    (ap:0<a) : (A.fill B).hasUniformDisks := by
  classical
  intro x
  by_cases ex : x∈B
  · obtain ⟨R,hR,only,allSheets⟩ := T.exceptional x ex
    have away {z:ℂ} (hz:z∈ball x R) (ne:z≠x) {g:ℂ→ℂ} :
        (A.fill B).admits z g ↔ A.admits z g := A.fill_ordinary (only z hz ne) g
    have extSheet {y:ℂ} (hy:y∈ball x R) (ny:y≠x) {f:ℂ→ℂ} (ad:A.admits y f) :
        ∃G:ℂ→ℂ,(∀z∈ball x R,(A.fill B).admits z G) ∧ f=ᶠ[𝓝 y] G := by
      obtain ⟨S,w,hw,proj,rep⟩ := allSheets y hy ny f ad
      obtain ⟨G,nG,whole,ag⟩ := S.full_disk ap
      refine ⟨G,?_,proj ▸ S.transfer_germ whole hw rep⟩
      intro z hz
      by_cases eq:z=x
      · subst z
        apply (A.fill_exceptional ex G).mpr
        refine ⟨nG,?_⟩
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds x hR),
          eventually_mem_nhdsWithin] with u hu nu using ag u hu nu
      · exact (away hz eq).mpr (ag z hz eq)
    refine ⟨R,hR,?_⟩
    intro y hy f ad
    by_cases eq:y=x
    · subst y
      obtain ⟨nf,near⟩ := (A.fill_exceptional ex f).mp ad
      have localNormal : ∀ᶠ z in 𝓝 x,MeromorphicNFAt f z := by
        rw [←nhdsNE_sup_pure x,Filter.eventually_sup]
        exact ⟨near.mono (fun _ az=>A.normal az),by simpa using nf⟩
      obtain ⟨t,tp,sub⟩ := Metric.mem_nhds_iff.mp
        (localNormal.and (ball_mem_nhds x hR))
      have ballNear : ∀ᶠ y in 𝓝 x,y∈ball x t := ball_mem_nhds x tp
      have regularHere := ballNear.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x)
      obtain ⟨y,ay,hyt,ny⟩ := (near.and (regularHere.and eventually_mem_nhdsWithin)).exists
      obtain ⟨G,ok,ey⟩ := extSheet (sub hyt).2 ny ay
      have identity := normalized_identity_on (U:=ball x t) isPreconnected_ball
        (fun z hz=>(sub hz).1) (fun z hz=>(A.fill B).normal (ok z (sub hz).2)) hyt ey
      exact ⟨G,ok,ballNear.mono (fun _ hz=>identity hz)⟩
    · exact extSheet hy eq ((away hy eq).mp ad)
  · obtain ⟨r,rp,none,all⟩ := T.regular x ex
    refine ⟨r,rp,?_⟩
    intro y hy f af
    obtain ⟨G,ag,eq⟩ := all y hy f ((A.fill_ordinary (none y hy) f).mp af)
    exact ⟨G,fun z hz=>(A.fill_ordinary (none z hz) G).mpr (ag z hz),eq⟩

#print axioms FinitePowerAtlas.uniform_disks
end ClosedSimilarity.CurvatureContinuation

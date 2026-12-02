import SolitonClassification.LogarithmicCoverLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function Metric
open scoped Topology Classical
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature AlgebraicContinuation ComplexStress

def PhysicalGermCover.InfiniteScalarWinding {k:ℝ→ℝ} {B:Set ℂ} {E:Type*} [TopologicalSpace E]
    (C:PhysicalGermCover k B E) (a b:ℝ) (x:ℂ) (R:ℝ) : Prop :=
  ∃L:LogCurvatureBranch (accessibleGerms C.projection C.cover.continuous C.value C.start) a b x R,
    L.IsLifted C.projection C.value C.start ∧ ∀z∈logDisk R,Injective (L.turnGerms z)

theorem PhysicalGermCover.winding_cast {f g:ℝ→ℝ} (eq:f=g) {B:Set ℂ} {E:Type*} [TopologicalSpace E]
    (C:PhysicalGermCover f B E) (a b:ℝ) (x:ℂ) (R:ℝ) :
    (eq ▸ C:PhysicalGermCover g B E).InfiniteScalarWinding a b x R ↔ C.InfiniteScalarWinding a b x R := by
  subst g
  rfl

/-- On a continuation cover over the complement of a closed discrete set, transcendental
physical curvature requires infinitely many distinct actual curvature germs over one
isolated point, on every isolating disk there. -/
theorem PhysicalGermCover.infinite_scalar_winding {a b T:ℝ} (P:PeriodicSupportProfile a b T) (pT:0<T)
    (transcendental:¬AlgebraicTrace P.k) {B:Set ℂ} (closed:IsClosed B)
    (iso:∀x∈B,∃R:ℝ,0<R ∧ ∀z∈ball x R,z≠x → z∉B)
    {E:Type*} [TopologicalSpace E] (C:PhysicalGermCover P.k B E) :
    ∃x∈B,(∃r:ℝ,0<r ∧ ∀z∈ball x r,z≠x → z∉B) ∧
      ∀R:ℝ,0<R → (∀z∈ball x R,z≠x → z∉B) → C.InfiniteScalarWinding a b x R := by
  classical
  by_contra! none
  let proj:=fun e:E=>(C.projection e:ℂ)
  let A:=accessibleGerms C.projection C.cover.continuous C.value C.start
  have hp:Continuous proj := continuous_subtype_val.comp C.cover.continuous
  have op:IsOpenMap proj := closed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap.comp C.cover.isOpenMap
  have initial:Follows proj C.value a b C.start := by
    refine ⟨C.representative,?_,C.read,?_⟩
    · simpa only [proj,C.base] using C.normal
    · simpa only [proj,C.base] using equation_from_real_chart P C.normal C.agree
  have transported (e:E) (reach:Joined C.start e) : Follows proj C.value a b e :=
    follows_on_component proj hp op C.value a b C.start C.chart initial reach
  have atlas:FinitePowerAtlas A B a b := by
    constructor
    · apply regular_disks_from_cover closed C.cover C.value C.start
      · intro e he
        obtain ⟨g,nf,rep⟩:=C.chart e he
        exact ⟨g,⟨nf,e,he,rfl,rep⟩,rep⟩
      · exact fun _ _ _ h=>h.2
    · intro x hx
      obtain ⟨R,rp,free,notInf⟩:=none x hx (iso x hx)
      refine ⟨R,rp,free,?_⟩
      intro y hy ny f ad
      obtain ⟨L,seed,lift⟩:=attained_logarithmic_branch C.cover C.value C.start transported rp free hy ny ad
      have collapse : ¬∀z∈logDisk R,Injective (L.turnGerms z) := fun inf=>notInf ⟨L,lift,inf⟩
      push Not at collapse
      obtain ⟨z,hz,collision⟩:=collapse
      obtain ⟨i,j,same,diff⟩:=Function.not_injective_iff.mp collision
      rcases lt_or_gt_of_ne diff with lt|gt
      · exact L.realizes_power_sheet rp hy ny seed hz lt same
      · exact L.realizes_power_sheet rp hy ny seed hz gt same.symm
  have ordinary : (C.seed:ℂ)∉B := C.base ▸ (C.projection C.start).property
  have ad:A.admits (C.seed:ℂ) C.representative := ⟨C.normal,C.start,Joined.refl _,C.base,C.read⟩
  have anal (s:ℝ) : AnalyticAt ℝ P.k s :=
    AnalyticAt.comp (f:=fun t:ℝ=>(P.k t:ℂ)) (x:=s)
      (Complex.reCLM.analyticAt (P.k s:ℂ)) (physical_real_analytic P (stress_uniform_existence a b) s)
  exact transcendental (algebraic_of_global (atlas.real_trace (P.dilation_pos pT) anal ordinary ad C.agree))

theorem PhysicalGermCover.rotating_accumulation_or_infinite_germs {c:ClosedUnitFrenetCurve} {a b vx vy:ℝ}
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (rot:b≠0) (varies:∃s t:ℝ,c.k s≠c.k t) {B:Set ℂ} (closed:IsClosed B) {E:Type*} [TopologicalSpace E]
    (C:PhysicalGermCover c.k B E) :
    (∃x∈B,∀r:ℝ,0<r → ∃z∈ball x r,z≠x ∧ z∈B) ∨
      ∃x∈B,(∃r:ℝ,0<r ∧ ∀z∈ball x r,z≠x → z∉B) ∧
        ∀R:ℝ,0<R → (∀z∈ball x R,z≠x → z∉B) → C.InfiniteScalarWinding a b x R := by
  classical
  by_cases iso:∀x∈B,∃r:ℝ,0<r ∧ ∀z∈ball x r,z≠x → z∉B
  · right
    obtain ⟨P,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
    have tr:=c.rotating_curvature_transcendental a b vx vy law rot varies
    let seed:PhysicalGermCover P.k B E := hk.symm ▸ C
    obtain ⟨x,hx,radius,winding⟩:=PhysicalGermCover.infinite_scalar_winding P c.period_pos (hk ▸ tr) closed iso seed
    exact ⟨x,hx,radius,fun R hr free=>(C.winding_cast hk.symm a b x R).mp (winding R hr free)⟩
  · left
    push Not at iso
    exact iso

#print axioms PhysicalGermCover.rotating_accumulation_or_infinite_germs
end ClosedSimilarity.CurvatureContinuation


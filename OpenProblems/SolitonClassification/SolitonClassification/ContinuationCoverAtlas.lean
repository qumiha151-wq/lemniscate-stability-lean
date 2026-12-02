import SolitonClassification.ContinuationCoverData
import SolitonClassification.ContinuationLiftedWinding
import SolitonClassification.ContinuationOrdinaryCover
import SolitonClassification.ContinuationFillAtlas

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Metric Function
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature RamifiedBounded

theorem finitePowerAtlas_of_cover {E:Type*} [TopologicalSpace E] {B:Set ℂ} (closed:IsClosed B)
    {p:E→(Bᶜ:Set ℂ)} (cover:IsCoveringMap p) (value:E→ℂ) (origin:E)
    {a b:ℝ}
    (localChart:∀e:E,Joined origin e → ∃g:ℂ→ℂ,MeromorphicNFAt g (p e:ℂ) ∧
      (value=ᶠ[𝓝 e] fun h=>g (p h)) ∧
      ordinaryResidual a b g=ᶠ[𝓝[≠] (p e:ℂ)] fun _=>0)
    (finiteOrbit:FiniteLocalWinding p origin) :
    FinitePowerAtlas (accessibleGerms p cover.continuous value origin) B a b := by
  let A:=accessibleGerms p cover.continuous value origin
  have chart (e:E) (re:Joined origin e) : ∃g:ℂ→ℂ,A.admits (p e:ℂ) g ∧
      (value=ᶠ[𝓝 e] fun h=>g (p h)) ∧
      ordinaryResidual a b g=ᶠ[𝓝[≠] (p e:ℂ)] fun _=>0 := by
    obtain ⟨g,nf,rep,law⟩:=localChart e re
    exact ⟨g,⟨nf,e,re,rfl,rep⟩,rep,law⟩
  constructor
  · exact regular_disks_from_cover closed cover value origin (fun e h=>by
      obtain ⟨g,ag,rep,_⟩ := chart e h
      exact ⟨g,ag,rep⟩) (fun _ _ _ h=>h.2)
  · intro x hx
    obtain ⟨R,rp,free,finite⟩ := finiteOrbit x hx
    refine ⟨R,rp,free,?_⟩
    intro y hy ny f ad
    obtain ⟨_,e,re,pe,ef⟩ := ad
    obtain ⟨q,hq,L,initial,cont,over,per,reached⟩ :=
      periodic_log_lift cover rp free hy ny e pe (by simpa only [pe] using finite e re (pe ▸ hy))
    let E' := {u:E // Joined origin u}
    let L' (z:ℂ) : E':=⟨L z,re.trans (reached z)⟩
    let p' (u:E') : ℂ := p u.1
    let v' (u:E') := value u.1
    have cont' (z:ℂ) (h:‖Complex.exp z‖<R) : ContinuousAt L' z := (cont z h).codRestrict _
    have per' : Periodic L' (q*turn) := fun z=>Subtype.ext (per z)
    have charts' (u:E') : ∃g:ℂ→ℂ,A.admits (p' u) g ∧ (v'=ᶠ[𝓝 u] fun h=>g (p' h)) ∧
        ordinaryResidual a b g=ᶠ[𝓝[≠] (p' u)] fun _=>0 := by
      obtain ⟨g,ag,eq,law⟩ := chart u.1 u.2
      exact ⟨g,ag,continuous_subtype_val.continuousAt.tendsto.eventually eq,law⟩
    let S:=logSheet rp p' v' charts' q hq L' cont' over per'
    let z:=Complex.log (y-x)
    let w:=Complex.exp (z/q)
    have qn : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
    have sz : (q:ℂ)*(z/q)=z := by field_simp
    have ez : Complex.exp z=y-x := Complex.exp_log (sub_ne_zero.mpr ny)
    have pw : w^q=y-x := by
      dsimp only [w]
      rw [←Complex.exp_nat_mul,sz,ez]
    have small : ‖w‖<S.r := by
      apply (pow_lt_pow_iff_left₀ (norm_nonneg _) S.rpos.le hq.ne').mp
      rw [←norm_pow,pw,show S.r^q=R from S.radius]
      exact mem_ball_iff_norm.mp hy
    have nw : w≠0 := Complex.exp_ne_zero _
    have atW : (windingValue q L' w).1=e :=
      (congrArg Subtype.val (windingValue_anchor hq per' z)).trans initial
    have usable {u:ℂ} (nu:u≠0) (hu:‖u‖<S.r) : ‖Complex.exp (q*Complex.log u)‖<R := by
      rw [Complex.exp_nat_mul,Complex.exp_log nu,norm_pow,←S.radius]
      exact pow_lt_pow_left₀ hu (norm_nonneg _) hq.ne'
    have cs:=windingValue_continuous per' nw (cont' _ (usable nw small))
    have startMap : Tendsto (fun u:ℂ=>(windingValue q L' u).1) (𝓝 w) (𝓝 e) := by
      simpa only [Function.comp_def,atW] using (continuous_subtype_val.continuousAt.comp cs).tendsto
    refine ⟨S,w,⟨nw,small⟩,by change x+w^q=y;rw [pw];ring,?_⟩
    filter_upwards [startMap.eventually ef,eventually_ne_nhds nw,
      continuous_norm.continuousAt.eventually_lt_const small] with u ee nu hu
    have proj : (p (windingValue q L' u).1:ℂ)=x+u^q := by
      simpa only [windingValue,L',Complex.exp_nat_mul,Complex.exp_log nu] using over _ (usable nu hu)
    change value (windingValue q L' u).1=f (x+u^q)
    simpa only [proj] using ee

#print axioms finitePowerAtlas_of_cover
end ClosedSimilarity.CurvatureContinuation

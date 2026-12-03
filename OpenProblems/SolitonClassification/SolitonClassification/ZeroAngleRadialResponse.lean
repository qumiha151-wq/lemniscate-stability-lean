import SolitonClassification.ZeroAngleCenterDifferential
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

noncomputable section
namespace ClosedSimilarity.AxisReturn.ZeroAngle
open Set Metric Filter SolitonClassification.Rotating
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- The central radial critical point persists uniquely near the Bernoulli crossing.
The signed normal support on this curve has positive derivative between 1/3 and 1/2. -/
theorem central_radial_response :
    ∃s : ℝ→ℝ, ∃c : ℝ, s 0=centerTime ∧ DifferentiableAt ℝ s 0 ∧ 1/3<c ∧ c<1/2 ∧
      (∀ᶠp : ℝ×ℝ in 𝓝 (0,centerTime), shotState p 3=0 ↔ s p.1=p.2) ∧
      (∀ᶠt : ℝ in 𝓝 0,shotState (t,s t) 3=0) ∧
      HasDerivAt (fun t=>shotState (t,s t) 2) c 0 := by
  obtain ⟨v,d,rhs⟩:=realBranch_strictDeriv (t:=0) (by norm_num [radius])
  obtain ⟨cl,cu,eq⟩:=transverse_components d.hasDerivAt rhs
  let q:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 6=>ℝ) 3).comp (shotStateDiff v)
  have Q : HasStrictFDerivAt (fun p=>shotState p 3) q ((0:ℝ),centerTime) := by
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 6=>ℝ) 3).hasStrictFDerivAt.comp _ (shotState_hasStrictFDeriv d)
  have inv : (q.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ,?_⟩
    apply ContinuousLinearMap.ext
    intro x
    simpa [q] using (eq 0 x).2.symm
  let s:=Q.implicitFunctionOfProdDomain inv
  have near:=Q.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  have along:=Q.eventually_apply_implicitFunctionOfProdDomain inv
  have val : s 0=centerTime := near.self_of_nhds.mp rfl
  have sd:= (Q.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).hasFDerivAt.hasDerivAt
  obtain ⟨w,ds⟩ : ∃w:ℝ,HasDerivAt s w 0 := ⟨_,sd⟩
  have pair := (hasDerivAt_id (0:ℝ)).prodMk ds
  let c:= column (realBranch 0) v centerTime 2
  refine ⟨s,c,val,ds.differentiableAt,cl,cu,?_,?_,?_⟩
  · simpa only [bernoulli_midpoint_support.2] using near
  · simpa only [bernoulli_midpoint_support.2] using along
  · have f:= (shotState_hasStrictFDeriv d).hasFDerivAt
    rw [←val] at f
    have g:=hasDerivAt_pi.mp (f.comp_hasDerivAt 0 pair) 2
    convert! g using 1
    simp [c,(eq 1 w).1]

#print axioms central_radial_response
end ClosedSimilarity.AxisReturn.ZeroAngle

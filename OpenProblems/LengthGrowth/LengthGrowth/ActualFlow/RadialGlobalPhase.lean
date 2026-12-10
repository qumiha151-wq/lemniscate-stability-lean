import LengthGrowth.ActualFlow.RadialPhaseUpdate
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace LengthGrowth.RadialWiener

/-- The single continuous phase on a spacetime strip (extended by constant
time outside the strip) retains the exact prescribed initial labeling and
the same angular drift everywhere. Local angle charts need no choices of
overlap constants. -/
theorem global_lift_with_drift {P A : ℝ} (p : C(ℝ×ℝ,Circle)) (φ:ℝ→ℝ)
    (cφ:Continuous φ) (initial:∀u,Circle.exp (φ u)=p (0,u))
    (periodic:∀t,Function.Periodic (fun u=>p (t,u)) P) (oldDrift:∀u,φ (u+P)=φ u+A) :
    ∃θ:C(ℝ×ℝ,ℝ),(∀u,θ (0,u)=φ u) ∧ (∀z,Circle.exp (θ z)=p z) ∧
      ∀t u,θ (t,u+P)=θ (t,u)+A := by
  obtain ⟨θ,⟨anchor,over⟩,_⟩:=Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts p (0,0) (φ 0) (initial 0)
  have project (z) : Circle.exp (θ z)=p z := congrFun over z
  have driftP (t u:ℝ) : p (t,u+P)=p (t,u) := periodic t u
  have at0 : (fun u:ℝ=>θ (0,u))=φ := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (θ.continuous.comp (continuous_const.prodMk continuous_id)) cφ _ 0 anchor
    funext u
    exact (project (0,u)).trans (initial u).symm
  have periodExp : Circle.exp A=1 := by
    have s : Circle.exp (φ 0)*Circle.exp A=Circle.exp (φ 0) := by
      rw [←Circle.exp_add,←oldDrift,initial,driftP,←initial]
    exact mul_left_cancel (s.trans (mul_one _).symm)
  let shift:=fun z:ℝ×ℝ=>(z.1,z.2+P)
  have cs:Continuous shift:=continuous_fst.prodMk (continuous_snd.add continuous_const)
  have d : (θ ∘ shift)=(fun z=>θ z+A) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (θ.continuous.comp cs) (θ.continuous.add continuous_const) _ (0,0) _
    · funext z
      change Circle.exp (θ (z.1,z.2+P))=Circle.exp (θ z+A)
      rw [project,driftP,Circle.exp_add,periodExp,mul_one,project]
    · change θ (0,0+P)=θ (0,0)+A
      rw [congrFun at0 (0+P),congrFun at0 0,oldDrift]
  exact ⟨θ,congrFun at0,project,fun t u=>congrFun d (t,u)⟩

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.global_lift_with_drift

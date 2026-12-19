import SolitonClassification.Limits.SolvedComponents

/-! # Exact section data and derivatives in the fast phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Solved
variable {e y : ℝ} {z : Box} (a : Solved e y z)
include a

theorem data :
    chi z 0=0 ∧ eta z 0=y ∧ u z 0=1 := by
  obtain ⟨i,j,k,_⟩ := a.components
  rw [chi,eta,u,i,j,k]
  change e*atPhase (invert _) 0=0 ∧ y*1+e*atPhase (invert _) 0=y ∧
      1+e*atPhase (invert _) 0=1
  simp [invert_at,centered_zero]

theorem chi_d (x : ℝ) :
    HasDerivAt (chi z) (e*(M (x+crest)^2*lapse z x+eta z x*twist z x)) x := by
  have d := (prim_d (xRate z) x).const_mul e
  rw [a.mean,sub_zero] at d
  rw [chi,a.components.1,←at_m]
  exact d

theorem eta_d (x : ℝ) :
    HasDerivAt (eta z) (e*(-V (x+crest)*lapse z x-chi z x*twist z x)) x := by
  have d := ((prim_d (yRate z) x).const_mul e).const_add (y*1)
  rw [(zero_other a.reflection).1,sub_zero] at d
  rw [eta,a.components.2.1,←at_v]
  exact d

theorem u_d (x : ℝ) :
    HasDerivAt (u z) (e*(-(1/2)*(V (x+crest)*force z x*u z x^3*lapse z x))) x := by
  have d := ((prim_d (uRate z) x).const_mul e).const_add 1
  rw [(zero_other a.reflection).2,sub_zero] at d
  have i : u z=atPhase (1+e • invert (uRate z)) := by rw [u,a.components.2.2.1]
  rw [←at_v]
  conv => enter [1];rw [i]
  exact d

theorem h_eq (x : ℝ) :
    h z x=1+e*(1/2*(M (x+crest)*force z x*u z x^3*h z x)) := by
  rw [←at_m]
  exact congrArg (fun f => atPhase f x) a.components.2.2.2

end Solved

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Solved.data
#print axioms ClosedSimilarity.Limits.Branch.Solved.chi_d
#print axioms ClosedSimilarity.Limits.Branch.Solved.eta_d
#print axioms ClosedSimilarity.Limits.Branch.Solved.u_d
#print axioms ClosedSimilarity.Limits.Branch.Solved.h_eq

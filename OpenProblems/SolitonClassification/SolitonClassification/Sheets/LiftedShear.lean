import SolitonClassification.Sheets.LiftedDerivative

/-! # The lifted return derivative has nilpotent part of order at most three -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem cube_zero {A : Frame →L[ℝ] Frame} {R : Body →L[ℝ] Body}
    (c : ∀ t, A (0,t)=(0,t)) (p : ∀ w, (A w).1=R w.1)
    (s : ∀ x, R (R x-x)=R x-x) (x : Frame) : ((A-1)^(3:ℕ) : Frame →L[ℝ] Frame) x=0 := by
  let T := A-1
  have h : (T (T x)).1=0 := by
    simp only [T,sub_apply,one_apply_eq_self,Prod.fst_sub,p,s,sub_self]
  have d : T (T x)=(0,(T (T x)).2) := Prod.ext h rfl
  change T (T (T x))=0
  rw [d]
  exact sub_eq_zero.mpr (c _)

theorem Ready.unipotent {σ t θ : ℝ} {G : ReturnMap} {k : ℕ}
    (a : Ready θ (seed σ t (elapsedAt (2*k) t)) G) (h : Sign σ) (i : 0<t) :
    Unipotent (linearPart G (seed σ t (elapsedAt (2*k) t)) ⊤) := by
  obtain ⟨F,w,u⟩ := shear_seed h i k
  exact fun x => ⟨3,cube_zero a.column (a.reduced w) u x⟩
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Ready.unipotent

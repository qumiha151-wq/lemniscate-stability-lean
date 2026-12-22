import Migration.Carrier.Macro.ReachableOutputs

/-! # Use a quotient to exclude a missing continuous forcing -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable {R : E → F → Prop}

def Separates (R : E → F → Prop) :=
  ∀ W : F →L[ℂ] ℂ, (∀ u f, R u f → W f = 0) → W = 0

theorem closed_separation (S : Submodule ℂ F) (h : IsClosed (S : Set F))
    {x : F} (e : x ∉ S) : ∃ W : F →L[ℂ] ℂ, (∀ y ∈ S, W y = 0) ∧ W x ≠ 0 := by
  have q : S.mkQL x ≠ 0 := fun z => e ((Submodule.Quotient.mk_eq_zero S).mp z)
  obtain ⟨T,p⟩ := SeparatingDual.exists_ne_zero (R:=ℂ) q
  refine ⟨T.comp S.mkQL,fun y u => ?_,p⟩
  rw [ContinuousLinearMap.comp_apply,Submodule.mkQL_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero S).mpr u,map_zero]

theorem Separates.dense (s : Separates R) (r : LinearPairs R) (y : F) :
    y ∈ (reachable r).topologicalClosure := by
  by_contra u
  obtain ⟨W,h,p⟩ := closed_separation _ (reachable r).isClosed_topologicalClosure u
  have v := s W fun x f t => h f ((reachable r).le_topologicalClosure
    (show f ∈ reachable r from ⟨x,t⟩))
  exact p (by rw [v,zero_apply])

theorem Separates.lift (s : Separates R) (r : LinearPairs R) {K : F →L[ℂ] F}
    (p : Approximable K) : K ∈ (solvable r).topologicalClosure := by
  apply p _ (solvable r).isClosed_topologicalClosure
  intro φ y
  let A := ContinuousLinearMap.smulRightL ℂ F F φ
  have v : reachable r ≤ (solvable r).topologicalClosure.comap A.toLinearMap :=
    fun _ q => (solvable r).le_topologicalClosure (rank_lift r q φ)
  exact (reachable r).topologicalClosure_minimal v
    ((solvable r).isClosed_topologicalClosure.preimage A.continuous) (s.dense r y)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Separates.lift

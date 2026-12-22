import Migration.Carrier.Macro.DensePairs

/-! # An exact bounded selection by one small norm correction -/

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

theorem solve_near [CompleteSpace F] (r : LinearPairs R)
    (h : (1 : F →L[ℂ] F) ∈ (solvable r).topologicalClosure) :
    ∃ P : F →L[ℂ] E, ∀ x, R (P x) x := by
  have v : (1 : F →L[ℂ] F) ∈ closure (solvable r : Set (F →L[ℂ] F)) := h
  obtain ⟨Y,y,q⟩ := Metric.mem_closure_iff.mp v 1 zero_lt_one
  rw [dist_eq_norm] at q
  have i : IsUnit Y := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one q
  obtain ⟨Z,rfl⟩ := i
  obtain ⟨P,p⟩ := y
  refine ⟨P.comp (Z⁻¹ : (F →L[ℂ] F)ˣ).val,fun x => ?_⟩
  have k := p ((Z⁻¹ : (F →L[ℂ] F)ˣ).val x)
  change R _ ((Z.val * (Z⁻¹ : (F →L[ℂ] F)ˣ).val) x) at k
  rw [Z.mul_inv] at k
  exact k

theorem graph_inverse [CompleteSpace F] (r : LinearPairs R)
    (s : Separates R) {K : F →L[ℂ] F} (p : Approximable K)
    (P : F →L[ℂ] E) (u : ∀ x, R (P x) (x-K x)) :
    ∃ Q : F →L[ℂ] E, ∀ x, R (Q x) x := by
  have m : 1-K ∈ solvable r := ⟨P,u⟩
  apply solve_near r
  have z := (solvable r).topologicalClosure.add_mem
    ((solvable r).le_topologicalClosure m) (s.lift r p)
  rwa [sub_add_cancel] at z

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.graph_inverse

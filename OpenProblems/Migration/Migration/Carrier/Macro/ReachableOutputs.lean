import Migration.Carrier.Macro.ApproximationIdeal

/-! # A graph argument allowing a nonunique solution on the free-end interval -/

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

/-- Both the unknown and the forcing are allowed to vary. No uniqueness
or bounded inverse is required in the definition of admissibility. -/
structure LinearPairs (R : E → F → Prop) : Prop where
  zero : R 0 0
  add : ∀ {u v x y}, R u x → R v y → R (u+v) (x+y)
  smul : ∀ z : ℂ, ∀ {u x}, R u x → R (z • u) (z • x)

variable {R : E → F → Prop}

def reachable (r : LinearPairs R) : Submodule ℂ F where
  carrier := {y | ∃ u, R u y}
  zero_mem' := ⟨0,r.zero⟩
  add_mem' := by
    rintro x y ⟨u,p⟩ ⟨v,q⟩
    exact ⟨u+v,r.add p q⟩
  smul_mem' := by
    rintro z x ⟨u,p⟩
    exact ⟨z • u,r.smul z p⟩

def solvable (r : LinearPairs R) : Submodule ℂ (F →L[ℂ] F) where
  carrier := {T | ∃ P : F →L[ℂ] E, ∀ x, R (P x) (T x)}
  zero_mem' := ⟨0,fun _ => r.zero⟩
  add_mem' := by
    rintro A B ⟨P,p⟩ ⟨Q,q⟩
    exact ⟨P+Q,fun x => r.add (p x) (q x)⟩
  smul_mem' := by
    rintro z A ⟨P,p⟩
    exact ⟨z • P,fun x => r.smul z (p x)⟩

theorem rank_lift (r : LinearPairs R) {y : F} (p : y ∈ reachable r)
    (φ : F →L[ℂ] ℂ) : φ.smulRight y ∈ solvable r := by
  obtain ⟨u,e⟩ := p
  exact ⟨φ.smulRight u,fun x => r.smul (φ x) e⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.rank_lift

import Migration.Carrier.Frequency.Resolvent

/-! # Check self-adjointness on the image of a Hilbert basis under a bounded equivalence -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {b : HilbertBasis ℤ ℂ E} {v : ℤ → E} {c : ℤ → ℝ}

theorem extend_eq (b : HilbertBasis ℤ ℂ E) (f g : E →L[ℂ] ℂ)
    (h : ∀ n, f (b n) = g (b n)) (x : E) : f x = g x := by
  have a := f.hasSum (b.hasSum_repr x)
  have d := g.hasSum (b.hasSum_repr x)
  exact (a.congr_fun (g := fun i => g (b.repr x i • b i))
    (fun n => by rw [map_smul,map_smul,h])).unique d

theorem symmetric_frame (b : HilbertBasis ℤ ℂ E) (A : E ≃L[ℂ] E) (S : E →L[ℂ] E)
    (h : ∀ n m, inner ℂ (S (A (b n))) (A (b m)) =
      inner ℂ (A (b n)) (S (A (b m)))) :
    S.toLinearMap.IsSymmetric := by
  let B := A.toContinuousLinearMap
  let T := S.comp B
  have p (n : ℤ) (x : E) : inner ℂ (S (A (b n))) (A x) =
      inner ℂ (A (b n)) (S (A x)) :=
    extend_eq b ((innerSL ℂ (T (b n))).comp B) ((innerSL ℂ (A (b n))).comp T) (h n) x
  intro x y
  obtain ⟨u,rfl⟩ := A.surjective x
  obtain ⟨v,rfl⟩ := A.surjective y
  exact extend_eq b ((innerSL ℂ (T u)).comp B) ((innerSL ℂ (A u)).comp T) (fun n => by
    change inner ℂ (S (A u)) (A (b n)) = inner ℂ (A u) (S (A (b n)))
    rw [← inner_conj_symm,← inner_conj_symm (A u),p n u]) v

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.symmetric_frame

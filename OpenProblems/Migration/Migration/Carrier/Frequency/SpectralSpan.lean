import Migration.Carrier.Frequency.SelfAdjointShift

/-! # Assemble bases of orthogonal subspaces using the kernel of a continuous functional -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
open scoped InnerProductSpace
open Module.End
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E}

omit [CompleteSpace E] in
theorem annihilate {I : Type*} (b : HilbertBasis I ℂ E) (g : E →L[ℂ] ℂ)
    (h : ∀ i, g (b i) = 0) (x : E) : g x = 0 := by
  have s := g.hasSum (b.hasSum_repr x)
  simp only [map_smul,h,smul_zero] at s
  exact s.unique hasSum_zero

omit [CompleteSpace E] in
theorem assembled_span {I : Type*} {α : I → Type*} (V : I → Submodule ℂ E)
    (b : ∀ i, HilbertBasis (α i) ℂ (V i))
    (h : (⨆ i, V i)ᗮ = ⊥) :
    (Submodule.span ℂ (Set.range (fun j : Σ i, α i => ((b j.1 j.2 : V j.1) : E))))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have a := (Submodule.mem_orthogonal' _ x).mp hx
  have p (i : I) (j : α i) : inner ℂ x ((b i j : V i) : E) = 0 :=
    a _ (Submodule.subset_span ⟨⟨i,j⟩,rfl⟩)
  have m : (⨆ i, V i) ≤ LinearMap.ker (innerSL ℂ x).toLinearMap := by
    apply iSup_le
    intro i y hy
    exact annihilate (b i) ((innerSL ℂ x).comp (V i).subtypeL)
      (p i) (⟨y,hy⟩ : V i)
  rw [← h]
  exact (Submodule.mem_orthogonal' _ x).mpr fun y hy => m hy

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.assembled_span

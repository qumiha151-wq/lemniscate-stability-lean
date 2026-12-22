import Migration.Carrier.Frequency.RemoveTranslations

/-! # Exact periodic zero eigenspace and geometric orthogonality at nonzero eigenvalues -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

variable {f : ℝ → ℂ} {μ : ℝ}

theorem zero_translation (e : CellEigen jacU jacV 0 0 f) : Translation f := by
  obtain ⟨V,W,rfl,q,d⟩ := e.jets
  have a := cyclic_zero.mp q
  have r (x) : V.J x = 0 := by simpa [Jet.image,pairC] using congrArg Complex.re (d x)
  have s (x) : W.J x = 0 := by simpa [Jet.image,pairC] using congrArg Complex.im (d x)
  obtain ⟨u,v,j⟩ := periodic_null.mp
    (show Null V.v ∧ Function.Periodic V.v (2*π) from
      ⟨⟨V,rfl,r⟩,fun x => congrArg Complex.re (a x)⟩)
  obtain ⟨w,z,k⟩ := periodic_null.mp
    (show Null W.v ∧ Function.Periodic W.v (2*π) from
      ⟨⟨W,rfl,s⟩,fun x => congrArg Complex.im (a x)⟩)
  exact ⟨u,v,w,z,congrArg₂ pairC j k⟩

theorem translation_zero (b : Translation f) : CellEigen jacU jacV 0 0 f := by
  obtain ⟨u,v,w,z,rfl⟩ := b
  obtain ⟨⟨V,r,j⟩,p⟩ := (periodic_null (f := translate u v)).mpr ⟨u,v,rfl⟩
  obtain ⟨⟨W,t,k⟩,q⟩ := (periodic_null (f := translate w z)).mpr ⟨w,z,rfl⟩
  apply jacobi_iff.mpr
  refine ⟨V,W,congrArg₂ pairC r t,?_,?_⟩
  · intro x
    simp only [Jet.value,r,t,pairC,p x,q x,phase,tone_zero,one_mul]
  intro x
  apply Complex.ext <;> simp [Jet.image,pairC,j,k]

theorem periodic_centered (e : CellEigen jacU jacV 0 μ f) (h : μ ≠ 0) : Centered f := by
  obtain ⟨V,W,rfl,q,d⟩ := e.jets
  obtain ⟨a,b⟩ := jet_constrained h q d
  exact ⟨a.orth,b.orth⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.zero_translation
#print axioms MigrationGeometry.Carrier.Frequency.translation_zero
#print axioms MigrationGeometry.Carrier.Frequency.periodic_centered

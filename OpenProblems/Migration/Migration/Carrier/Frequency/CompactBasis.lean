import Migration.Carrier.Frequency.SpectralSpan

/-! # A Hilbert basis with real nonzero eigenvalues for compact injective self-adjoint maps -/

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

theorem eigenspace_bases (T : E →L[ℂ] E) :
    ∃ w : ∀ z : ℂ, Set (eigenspace T.toLinearMap z),
      Nonempty (∀ z, HilbertBasis (w z) ℂ (eigenspace T.toLinearMap z)) := by
  have h (z : ℂ) : ∃ w : Set (eigenspace T.toLinearMap z),
      Nonempty (HilbertBasis w ℂ (eigenspace T.toLinearMap z)) := by
    let _ : CompleteSpace (eigenspace T.toLinearMap z) := (T.isClosed_eigenspace z).completeSpace_coe
    obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ (eigenspace T.toLinearMap z)
    exact ⟨w,⟨b⟩⟩
  choose w b using h
  exact ⟨w,⟨fun z => Classical.choice (b z)⟩⟩

theorem compact_basis (c : IsCompactOperator T) (a : T.toLinearMap.IsSymmetric)
    (d : Function.Injective T) :
    ∃ (I : Type u) (b : HilbertBasis I ℂ E) (r : I → ℝ),
      ∀ i, r i ≠ 0 ∧ T (b i) = (r i : ℂ) • b i := by
  obtain ⟨w,⟨v⟩⟩ := eigenspace_bases T
  let I := Σ z, w z
  let x (i : I) : E := v i.1 i.2
  have e : Orthonormal ℂ x :=
    a.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun z => ⇑(v z)) (fun z => (v z).orthonormal)
  have h := assembled_span (α := fun z => ↥(w z)) (eigenspace T.toLinearMap) v
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot c a)
  let b := HilbertBasis.mkOfOrthogonalEqBot e h
  have k : ⇑b = x := HilbertBasis.coe_mkOfOrthogonalEqBot e h
  refine ⟨I,b,fun i => i.1.re,fun i => ?_⟩
  have m : b i ∈ eigenspace T.toLinearMap i.1 := by
    rw [k]
    exact (v i.1 i.2).property
  have t : b i ≠ 0 := b.orthonormal.ne_zero i
  have r := Complex.conj_eq_iff_re.mp (a.conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector ⟨m,t⟩))
  have f : T (b i) = (i.1.re:ℂ) • b i := by
    rw [r]
    exact mem_eigenspace_iff.mp m
  refine ⟨fun u => t (d ?_),f⟩
  change i.1.re = 0 at u
  rw [f,u,Complex.ofReal_zero,zero_smul,map_zero]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.compact_basis

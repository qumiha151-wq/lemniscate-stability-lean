import SolitonClassification.Ray.CubeMiranda

/-! # Simultaneous zeros on an arbitrary coordinate box -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem miranda {ι : Type} [Fintype ι] {a b : ι → ℝ} {F : (ι → ℝ) → ι → ℝ} (w : a≤b)
    (c : ContinuousOn F (Icc a b))
    (l : ∀ x∈Icc a b, ∀ i, x i=a i → F x i≤0)
    (u : ∀ x∈Icc a b, ∀ i, x i=b i → 0≤F x i) : ∃ x∈Icc a b, F x=0 := by
  have m : MapsTo (Cube.affine a b) (Cube.unit ι) (Icc a b) :=
    fun _ h => Cube.affine_mem w h
  have r : Continuous (Cube.affine a b) := by unfold Cube.affine;fun_prop
  have v : Cube.Signs (F ∘ Cube.affine a b) := by
    intro x h i
    exact ⟨fun p => l _ (m h) _ (by simp [Cube.affine,p]),
      fun p => u _ (m h) _ (by simp [Cube.affine,p])⟩
  obtain ⟨x,h,j⟩ := Cube.miranda (c.comp r.continuousOn m) v
  exact ⟨_,m h,j⟩

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.miranda

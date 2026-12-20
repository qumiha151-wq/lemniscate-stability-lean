import SolitonClassification.Reflection.CompactFamilies

/-! # Diagonal evaluation and parameters shared by a convergent sequence -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def constant {X : Type} [TopologicalSpace X] [CompactSpace X] :
    E →L[ℝ] C(X,E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const X
      map_add' _ _ := by ext;rfl
      map_smul' _ _ := by ext;rfl } 1
    (fun z => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      exact fun _ => le_rfl)

def diagonal (ρ : Data Index) : Data (Data E) →L[ℝ] Data E :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun n => f n (ρ n),f.continuous.eval ρ.continuous⟩
      map_add' _ _ := by ext;rfl
      map_smul' _ _ := by ext;rfl } 1
    (fun z => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      exact fun n => ((z n).norm_coe_le_norm (ρ n)).trans (z.norm_coe_le_norm n))

theorem constant_apply {X : Type} [TopologicalSpace X] [CompactSpace X] (e : E) (x : X) :
    constant e x=e := rfl
theorem diagonal_apply (ρ : Data Index) (f : Data (Data E)) (n : Index) :
    diagonal ρ f n=f n (ρ n) := rfl

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.diagonal
#print axioms ClosedSimilarity.Limits.Selected.Family.constant

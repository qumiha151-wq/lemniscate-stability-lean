import SolitonClassification.Reflection.ImplicitNeighborhood

/-! # Continuous linear maps for varying parameters and initial values -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {X P E : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def assemble : C(X,P) × C(X,E) →L[ℝ] C(X,P × E) :=
  LinearMap.mkContinuous
    { toFun z := z.1.prodMk z.2
      map_add' _ _ := by ext <;> rfl
      map_smul' _ _ := by ext <;> rfl } 1
    (fun z => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      exact max_le_max (z.1.norm_coe_le_norm x) (z.2.norm_coe_le_norm x))

theorem assemble_apply (z : C(X,P) × C(X,E)) (x : X) :
    assemble z x=(z.1 x,z.2 x) := rfl

def share : Data E →L[ℝ] Path E := ContinuousMap.compCLM ℝ E ContinuousMap.fst

def sectionAt (t : Interval) : Path E →L[ℝ] Data E :=
  ContinuousMap.compCLM ℝ E ⟨fun n => (n,t),continuous_id'.prodMk continuous_const⟩

def fiber (n : Index) : Path E →L[ℝ] C(Interval,E) :=
  ContinuousMap.compCLM ℝ E ⟨fun t => (n,t),continuous_const.prodMk continuous_id'⟩

theorem share_apply (z : Data E) (x : Domain) : share z x=z x.1 := rfl
theorem sectionAt_apply (t : Interval) (z : Path E) (n : Index) :
    sectionAt t z n=z (n,t) := rfl
theorem fiber_apply (n : Index) (z : Path E) (t : Interval) : fiber n z t=z (n,t) := rfl

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.assemble_apply
#print axioms ClosedSimilarity.Limits.Selected.Family.share_apply
#print axioms ClosedSimilarity.Limits.Selected.Family.sectionAt_apply
#print axioms ClosedSimilarity.Limits.Selected.Family.fiber_apply

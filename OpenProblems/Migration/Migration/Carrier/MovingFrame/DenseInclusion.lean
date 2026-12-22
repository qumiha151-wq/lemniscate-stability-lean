import Migration.Carrier.MovingFrame.FrameContinuous

/-! # Continuous coefficient paths are dense in the time-integral space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

theorem put_inc (h : Lifts 0 (incl a b) J) (i : Slot) (x : Paths a b) :
    J (put i x) = put i (incl a b x) := by
  apply data_ext
  intro j
  rw [h.plain,get_put,get_put]
  split <;> simp

theorem dense_inc (h : Lifts 0 (incl a b) J) : DenseRange J := by
  let W := LinearMap.range J.toLinearMap
  have c := W.isClosed_topologicalClosure
  have col (i : Slot) (y : Data a b) : put i y ∈ W.topologicalClosure := by
    apply (incl_dense a b).induction_on (p:=fun z => put i z ∈ W.topologicalClosure) y
    · exact c.preimage (put i).continuous
    intro x
    exact W.le_topologicalClosure ⟨put i x,put_inc h i x⟩
  intro f
  apply c.mem_of_tendsto (data_cols f)
  exact Eventually.of_forall fun _ => W.topologicalClosure.sum_mem (fun i _ => col i _)

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.put_inc
#print axioms MigrationGeometry.Carrier.MovingFrame.dense_inc

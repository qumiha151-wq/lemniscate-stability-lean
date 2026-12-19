import SolitonClassification.Limits.WindingBounds

/-! # Slow observations with a free periodic phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

/-- Two copies of slow time, with a continuous test function of the phase at
each time. They will represent one orbit and its time reversal. -/
abbrev Test := Bool → C(ℝ, Wave)
abbrev Reading := Test →ₗ[ℝ] ℝ

def lift : Wave →ₐ[ℝ] Test where
  toFun c _ := ContinuousMap.const ℝ c
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def frozen : Test →ₗ[ℝ] Test where
  toFun f b := ⟨fun t => avg (f b t) • (1:Wave),
    (avg.continuous.comp (f b).continuous).smul continuous_const⟩
  map_add' f g := by
    funext b;ext t
    simp [map_add,add_smul]
  map_smul' r f := by
    funext b;ext t
    simp [map_smul,smul_smul]

theorem projected (f : Test) (b : Bool) (t : ℝ) :
    frozen f b t=avg (f b t) • (1:Wave) := rfl

def center (T : Reading) := T-T.comp frozen

theorem center_apply (T : Reading) (f : Test) : center T f=T f-T (frozen f) := rfl

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.projected
#print axioms ClosedSimilarity.Limits.Exponential.center_apply

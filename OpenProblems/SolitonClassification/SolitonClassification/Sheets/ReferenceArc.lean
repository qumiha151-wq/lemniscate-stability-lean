import SolitonClassification.Sheets.HalfHeading

/-! # Reference solutions and their first derivatives in the fast chart -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
def modelWave (θ : ℝ) (z : Frame) :=
  frozen (probe θ span) (windowForce span ((0,0),z))

def markedField (θ ε : ℝ) (z : Frame) (t : ℝ) :=
  instantaneous (widthTime/(z.1.2+ε*atPhase (fast z.1.1.1 z.1.1.2) (probeAt θ t)))
    0 0 z (probeAt θ t)

theorem picked {z : Frame} {ε : ℝ} (b : ((ε,0),z)∈admissibleAt span) (θ t : ℝ) :
    (probe θ span).pick ⊤ t (windowForce span ((ε,0),z))=markedField θ ε z t :=
  read_at _ _ _ _ (local_at θ span ⊤ t) _ _ _ _ _ b

theorem modelWave_d (θ : ℝ) {z : Frame} (i : 0<z.1.2) (t : ℝ) :
    HasDerivAt (modelWave θ z) (markedField θ 0 z t) t := by
  rw [←picked (show ((0,0),z)∈admissibleAt span from in_arena _ i)]
  exact frozen_d _ _ _

theorem model_zero (θ : ℝ) (z : Frame) : modelWave θ z 0=0 := by
  simp [modelWave,frozen]

theorem wave_d (F G : Wave) (h : Diff F G) (θ t : ℝ) :
    HasDerivAt (fun s => atPhase F (probeAt θ s))
      (widthTime*atPhase G (probeAt θ t)) t := by
  apply ((h (probeAt θ t)).comp t (((hasDerivAt_id' t).const_mul span).add_const θ)).congr_deriv
  unfold widthTime
  ring
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.modelWave_d

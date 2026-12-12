import LengthGrowth.ActualFlow.ReadMeasure
import LengthGrowth.ActualFlow.ReadSliceSource
import LengthGrowth.ActualFlow.ReadBudget

/-! A criterion involving just two integral estimates. There is no
postulated source map, regularization, measurability, or L² input data. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}

theorem criterion (ha : Matching.Front a) {r c : ℝ}
    (hr : 0 < r) (hradius : Real.sqrt R * r ≤ readRadius D a.w η K M N J ρ / 2)
    (hc : 0 ≤ c) (hc' : c < 1)
    (hz : sourceBudget R a.w η (S.source 0) ((1-c)*r))
    (hlip : ∀ g j : Forcing, ‖g‖ ≤ r → ‖j‖ ≤ r →
      sourceBudget R a.w η (S.source g - S.source j) (c*‖g-j‖)) :
    ∃! g : Forcing, S.solves r g :=
  S.fixed_budget ha hr hradius hc hc' S.source_meas (fun _ => S.source_mem) hz hlip

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.criterion

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Bilinear
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows
set_option maxHeartbeats 650000

variable {X E 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The row at x acts on the input before taking the L² equivalence class. -/
def action : Lp (E →L[𝕜] 𝕜) 2 μ →L[𝕜] E →L[𝕜] Lp 𝕜 2 μ :=
  ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] 𝕜)).flip.compLpL₂ 2 μ).flip

def lift (R : Lp (E →L[𝕜] 𝕜) 2 μ) : E →L[𝕜] Lp 𝕜 2 μ := action R

theorem lift_apply (R : Lp (E →L[𝕜] 𝕜) 2 μ) (v : E) :
    ⇑(lift R v) =ᵐ[μ] fun x => R x v :=
  ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] 𝕜)).flip v).coeFn_compLp R

theorem action_norm : ‖action (E:=E) (𝕜:=𝕜) (μ:=μ)‖ ≤ 1 := by
  rw [action,ContinuousLinearMap.opNorm_flip]
  refine (ContinuousLinearMap.norm_compLpL₂_le _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)

theorem lift_norm (R : Lp (E →L[𝕜] 𝕜) 2 μ) : ‖lift R‖ ≤ ‖R‖ :=
  by
    unfold lift
    let T := action (E:=E) (𝕜:=𝕜) (μ:=μ)
    have h : ‖T‖ ≤ 1 := action_norm (E:=E) (𝕜:=𝕜) (μ:=μ)
    exact le_trans (T.le_opNorm R) (mul_le_of_le_one_left (norm_nonneg R) h)

theorem lift_add (R S : Lp (E →L[𝕜] 𝕜) 2 μ) :
    lift (R+S) = lift R + lift S := map_add action R S

theorem lift_continuous : Continuous (lift (E:=E) (𝕜:=𝕜) (μ:=μ)) := action.continuous

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.lift_norm

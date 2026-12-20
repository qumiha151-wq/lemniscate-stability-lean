import SolitonClassification.Cycles.InverseTransport

/-! # Strict differentiability controls moving secants at any magnification -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Asymptotics

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} {l : Filter ι}

theorem diminish {e : ι → F} {u : ι → E} {c : ι → ℝ} {v : E}
    (s : e =o[l] u) (a : Tendsto (fun n => c n • u n) l (𝓝 v)) :
    Tendsto (fun n => c n • e n) l (𝓝 0) := by
  have t : (fun n => c n • e n) =o[l] (fun n => ‖c n • u n‖) := by
    apply isLittleO_iff.mpr
    intro ε i
    filter_upwards [s.bound i] with n b
    rw [norm_norm,norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  exact t.tendsto_zero_of_tendsto a.norm

theorem secant {G : E → F} {A : E →L[ℝ] F} {x y : ι → E} {z v : E} {c : ι → ℝ}
    (h : HasStrictFDerivAt G A z) (a : Tendsto x l (𝓝 z)) (b : Tendsto y l (𝓝 z))
    (r : Tendsto (fun n => c n • (x n-y n)) l (𝓝 v)) :
    Tendsto (fun n => c n • (G (x n)-G (y n))) l (𝓝 (A v)) := by
  have w := diminish (h.isLittleO.comp_tendsto (a.prodMk_nhds b)) r
  simpa only [Function.comp_apply,smul_sub,map_sub,map_smul,sub_add_cancel,zero_add] using
    w.add ((A.continuous.tendsto _).comp r)

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.secant

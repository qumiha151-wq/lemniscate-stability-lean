import SolitonClassification.Mirror.ThreeShapes
import SolitonClassification.ShearReturn

/-! # Partial derivative of a family of sampled endpoints at the limiting frequency -/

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

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def endMap (F : P × E → Family.Data E) (n : Index) (v : P × E) := F v n

def linearPart (F : P × E → Family.Data E) (v : P × E) (n : Index) : E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ n).comp ((fderiv ℝ F v).comp (ContinuousLinearMap.inr ℝ P E))

theorem linear_value (F : P × E → Family.Data E) (v : P × E) (n : Index) (x : E) :
    linearPart F v n x=fderiv ℝ F v (0,x) n := rfl

theorem motion_limit [ProperSpace E] (F : P × E → Family.Data E) (v : P × E)
    {ε : ℝ} (i : 0<ε) :
    ∀ᶠ n in 𝓝 (⊤ : Index), ‖linearPart F v n-linearPart F v ⊤‖≤ε := by
  have j : ∀ᶠ n in 𝓝 (⊤ : Index), ∀ x∈Metric.sphere (0:E) 1,
      ‖linearPart F v n x-linearPart F v ⊤ x‖<ε := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x _
    have d : Continuous (fun t : Index × E =>
        ‖linearPart F v t.1 t.2-linearPart F v ⊤ t.2‖) :=
      ((((fderiv ℝ F v).continuous.comp (continuous_const.prodMk continuous_snd)).eval
        continuous_fst).sub ((linearPart F v ⊤).continuous.comp continuous_snd)).norm
    exact (d.tendsto (⊤,x)).eventually_lt_const (by simpa using i)
  filter_upwards [j] with n w
  apply ContinuousLinearMap.opNorm_le_of_unit_norm i.le
  intro x e
  exact (w x (by rwa [Metric.mem_sphere,dist_zero_right])).le

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.motion_limit

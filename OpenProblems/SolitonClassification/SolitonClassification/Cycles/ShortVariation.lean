import SolitonClassification.Cycles.ShortFlow

/-! # A smooth divided displacement gives the required local variation -/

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

theorem SmoothStep.pulse {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H : P × E → E} {a : P} {p : ℕ → P} {J : ℕ → E → E}
    {V : E → E} {z : E} {c : ℕ → ℝ} (u : SmoothStep H a p z c J V)
    (t : Tendsto c atTop atTop) : Pulse J z c (V z) (fderiv ℝ V z) := by
  refine ⟨?_,fun h => u.limit h,?_⟩
  · intro x b
    have d := (t.inv_tendsto_atTop.smul (u.limit b)).add b
    rw [zero_smul,zero_add] at d
    apply d.congr'
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with n i
    rw [Pi.inv_apply,inv_smul_smul₀ i.ne',sub_add_cancel]
  intro x y w b d f
  have k : Tendsto (fun n => c n • ((p n,y n)-(p n,x n))) atTop (𝓝 ((0:P),w)) := by
    simpa only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero] using
      (tendsto_const_nhds (x:=(0:P))).prodMk_nhds f
  have o := secant (u.smooth.hasStrictFDerivAt (by simp)) (u.params.prodMk_nhds d)
    (u.params.prodMk_nhds b) k
  rw [u.differential] at o
  apply o.congr'
  filter_upwards [u.eq d,u.eq b] with n i j
  rw [←i,←j,←smul_sub,smul_smul,pow_two]

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.SmoothStep.pulse

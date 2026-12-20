import SolitonClassification.Cycles.CenteredDifference

/-! # Differentiation of the first derivative gives the scaled slope limit -/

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

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x h : ℕ → E} {z v : E} {c : ℕ → ℝ} {G : E → F}
    (s : ContDiffAt ℝ ∞ G z) (a : Tendsto x atTop (𝓝 z))
    (b : Tendsto h atTop (𝓝 0)) (d : Tendsto (fun n => c n • h n) atTop (𝓝 v))

include s a b d

theorem slope_limit (t : ℝ) :
    Tendsto (fun r => c r.1^2 • centerSlope G (x r.1) (h r.1) r.2)
      (focus t) (𝓝 ((2*t) • curvature G z v)) := by
  have i : Tendsto (@Prod.fst ℕ ℝ) (focus t) atTop := tendsto_fst
  have j : Tendsto (@Prod.snd ℕ ℝ) (focus t) (𝓝 t) := tendsto_snd
  have p := a.comp i
  have q := j.smul (b.comp i)
  have r := j.smul (d.comp i)
  rw [smul_zero] at q
  have k : Tendsto (fun w : ℕ × ℝ => c w.1 • ((x w.1+w.2 • h w.1)-(x w.1-w.2 • h w.1)))
      (focus t) (𝓝 ((2*t) • v)) := by
    simp only [add_sub_sub_cancel,two_mul,add_smul,smul_add]
    simpa only [Function.comp_apply,smul_comm _ (c _)] using r.add r
  have o := secant ((s.fderiv_right (m:=∞) (by simp)).hasStrictFDerivAt (by simp))
    (by simpa only [add_zero] using! p.add q) (by simpa only [sub_zero] using! p.sub q) k
  simpa only [Function.comp_def,centerSlope,curvature,map_smul,smul_apply,
    smul_smul,pow_two] using! ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (o.prodMk_nhds (d.comp i)))

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.slope_limit

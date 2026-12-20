import SolitonClassification.Cycles.OppositeOffset

/-! # Sample a single wave segment from a chosen phase -/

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
def launchRead (θ r t : ℝ) : Wave →L[ℝ] ℝ :=
  ContinuousMap.evalCLM ℝ ((r*t+θ:ℝ) : AddCircle cycle)

theorem launch_cont (θ r : ℝ) (v : ℝ → Wave) (h : Continuous v) :
    Continuous (fun t => launchRead θ r t (v t)) :=
  h.eval ((AddCircle.continuous_mk' cycle).comp
    ((continuous_const.mul continuous_id').add continuous_const))

def localSampler (θ r : ℝ) : Sampler Wave ℝ where
  pick _ := launchRead θ r
  bound _ _ z := z.norm_coe_le_norm _
  regular _ := launch_cont θ r
  primitive z := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _
      (continuous_subtype_val.comp continuous_snd)
    have g : Continuous (fun p : Domain × ℝ => slice z p.1.1 p.2) :=
      z.continuous.comp (continuous_fst.fst.prodMk (clip_c.comp continuous_snd))
    exact g.eval ((AddCircle.continuous_mk' cycle).comp
      ((continuous_const.mul continuous_snd).add continuous_const))

theorem local_at (θ r : ℝ) (i : Index) (t : ℝ) (f : Wave) :
    (localSampler θ r).pick i t f=atPhase f (r*t+θ) := rfl

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.local_at

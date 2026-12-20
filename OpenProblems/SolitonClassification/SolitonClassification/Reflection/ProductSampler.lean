import SolitonClassification.Reflection.PeriodicSampler

/-! # Simultaneous sampling of finite systems with the maximum norm -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Sampler
variable (b : Sampler V E)

variable {U F : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (c : Sampler U F)

theorem joint (z : Path (V × U)) : Continuous (fun p : Domain =>
    ∫ t in (0:ℝ)..(p.2:ℝ), ((b.pick p.1 t).prodMap (c.pick p.1 t)) (slice z p.1 t)) := by
  let f : Path V := ⟨fun x => (z x).1,z.continuous.fst⟩
  let g : Path U := ⟨fun x => (z x).2,z.continuous.snd⟩
  apply ((b.primitive f).prodMk (c.primitive g)).congr
  intro p
  have h : Continuous (fun t => ((b.pick p.1 t).prodMap (c.pick p.1 t)) (slice z p.1 t)) :=
    (b.scan_c f p.1).prodMk (c.scan_c g p.1)
  apply Prod.ext
  · exact (ContinuousLinearMap.fst ℝ E F).intervalIntegral_comp_comm
      (h.intervalIntegrable _ _)
  exact (ContinuousLinearMap.snd ℝ E F).intervalIntegral_comp_comm
    (h.intervalIntegrable _ _)

def pair : Sampler (V × U) (E × F) where
  pick n t := (b.pick n t).prodMap (c.pick n t)
  bound n t z := max_le_max (b.bound n t z.1) (c.bound n t z.2)
  regular n _ h := (b.regular n _ h.fst).prodMk (c.regular n _ h.snd)
  primitive := b.joint c

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.joint
#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.pair

import SolitonClassification.Limits.CoreLimit

/-! # At the stress maximum the angular observation has a scalar leading term -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

variable {P : ℕ → Exponential.Circuit} (G : ∀ n, (P n).slow.Chart)
    (h : Tendsto (fun n => (P n).H) atTop atTop)

include h

theorem initial_limit {z : Slow}
    (l : Approach (fun n => arc (G n)) (fun n => speed (P n) true) z) :
    Tendsto (fun n => (arc (G n)).argument (P n).H⁻¹ 0) atTop
      (𝓝 ((z.w 0*f₀ (z.x 0) (z.y 0):ℝ)+(↑(z.w 0*g₀ (z.x 0) (z.y 0):ℝ):ℂ)*Complex.I)) := by
  have c : Tendsto (@id ℕ) atTop atTop := tendsto_id
  have k := c.prodMk (tendsto_const_nhds (x:=(0:ℝ)))
  have a := core_limit ((l.x 0).comp k) ((l.y 0).comp k) ((l.w 0).comp k)
    (l.live 0) (tendsto_inv_atTop_zero.comp h) (fun n => (arc (G n)).θ 0)
  refine a.congr fun n => ?_
  have e : (arc (G n)).ψ 0=0 := by simp [arc,cumulative]
  rw [Arc.argument,corrected,e,mul_zero,spin_zero,one_mul];rfl

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.initial_limit

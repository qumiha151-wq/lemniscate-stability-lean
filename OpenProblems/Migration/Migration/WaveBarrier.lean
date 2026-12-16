import Migration.WaveMaximum
import Migration.WaveEntropy

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s t P : ℝ} (p : Sheet (Icc s t) E)
namespace Sheet

/-- A loss at every point can be integrated in time as a scalar barrier. -/
theorem compare (hst : s ≤ t) (hp : 0 < P)
    (cont : ContinuousOn (Function.uncurry p.R) (Icc s t ×ˢ Icc 0 P))
    (per : ∀ r ∈ Icc s t, Function.Periodic (p.R r) P)
    {A a : ℝ → ℝ} (da : ∀ r ∈ Icc s t, HasDerivAt A (a r) r)
    (bd : ∀ r ∈ Icc s t, ∀ x, a r ≤ ‖p.V r x‖ ^ 2)
    {C : ℝ} (start : ∀ x, p.R s x ≤ C) (x : ℝ) :
    p.R t x + A t ≤ C + A s := by
  apply circle (f := fun r z => p.R r z + A r) (j := p.flux)
    (d := p.D) (h := fun r z => p.source r z + a r)
    (c := fun r z => (p.source r z + p.loss r z) / p.D r z) hst hp
  · exact cont.add ((show ContinuousOn A (Icc s t) from
      fun r hr => (da r hr).continuousAt.continuousWithinAt).comp continuous_fst.continuousOn
        (fun _ h => h.1))
  · intro r hr z
    exact congrArg (· + A r) (per r hr z)
  · intro r hr z
    exact (p.time hr z).add (da r hr)
  · exact fun _ hr => p.positive hr
  · exact fun _ hr z => (p.space hr z).add_const _
  · exact fun _ hr => p.flux_law hr
  · intro r hr z h
    have k : p.source r z + p.loss r z ≤ 0 := by
      by_contra! k
      exact (div_pos k (p.positive hr z)).not_ge h
    exact le_trans (add_le_add_right (bd r hr z) _) k
  · exact fun z => add_le_add_left (start z) _

theorem bound (hst : s ≤ t) (hp : 0 < P)
    (cont : ContinuousOn (Function.uncurry p.R) (Icc s t ×ˢ Icc 0 P))
    (per : ∀ r ∈ Icc s t, Function.Periodic (p.R r) P)
    {C : ℝ} (start : ∀ x, p.R s x ≤ C) (x : ℝ) : p.R t x ≤ C := by
  simpa only [add_zero] using p.compare hst hp cont per (fun r _ => hasDerivAt_const r 0)
    (fun _ _ _ => sq_nonneg _) start x

theorem no_collapse (hst : s ≤ t) (hp : 0 < P)
    (cont : ContinuousOn (Function.uncurry p.R) (Icc s t ×ˢ Icc 0 P))
    (per : ∀ r ∈ Icc s t, Function.Periodic (p.R r) P)
    {C : ℝ} (start : ∀ x, p.R s x ≤ C) (x : ℝ) :
    p.M x ^ 2 ≤ (2 * C - p.a * ‖p.X t x‖^2) * ‖p.G t x‖^2 := by
  have b := p.bound hst hp cont per start x
  have hx := p.regular t (right_mem_Icc.mpr hst) x
  unfold R at b
  rw [p.volume (right_mem_Icc.mpr hst), p.rate,← mul_div_assoc,← sq] at b
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp (by linarith)

end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.compare
#print axioms MigrationGeometry.Wave.Sheet.no_collapse

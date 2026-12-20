import SolitonClassification.Limits.VanishingContrast

/-! # The antiderivative of a sampled wave converges locally uniformly -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

def scan (r : ℝ) (v : ℝ → Wave) (x : ℝ) := atPhase (v x) (r*x)
def sumTo (r : ℝ) (v : ℝ → Wave) := cumulative (scan r v)

theorem scan_c (r : ℝ) {v : ℝ → Wave} (j : Continuous v) :
    Continuous (scan r v) :=
  j.eval ((AddCircle.continuous_mk' cycle).comp (continuous_const.mul continuous_id'))

theorem primitive_limit {r : ℕ → ℝ} {f : ℕ → ℝ → Wave} {F : ℝ → Wave}
    (a : Tendsto r atTop atTop) (j : ∀ n, Continuous (f n))
    (d : ∀ t, Tendsto (fun p => f p.1 p.2) (focus t) (𝓝 (F t))) (x : ℝ) :
    Tendsto (fun p => sumTo (r p.1) (f p.1) p.2) (focus x)
      (𝓝 (cumulative (fun t => avg (F t)) x)) := by
  have i : Tendsto Prod.fst (focus x) atTop := tendsto_fst
  have h : Rapid (focus x) (fun n y => r n.1*y) := by
    simpa only [add_zero,Function.comp_def] using affine (a.comp i) (fun _ => 0)
  have u (t : ℝ) : Tendsto (fun p : (ℕ × ℝ) × ℝ => f p.1.1 p.2)
      (focus x ×ˢ 𝓝 t) (𝓝 (F t)) :=
    (d t).comp (i.prodMap tendsto_id)
  exact h.average (fun n => scan_c (r n.1) (j n.1))
    (sample_tracks (f:=fun n : ℕ × ℝ => f n.1) u) (avg.continuous.comp (continuous_of_focus d))
    tendsto_const_nhds tendsto_snd

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.scan_c
#print axioms ClosedSimilarity.Limits.Selected.Response.primitive_limit

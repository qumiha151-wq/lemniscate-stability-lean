import SolitonClassification.Limits.DriftSignal

/-! # Averaging the second drift up to moving endpoints -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

open Averaging
namespace Approach
variable {p : ℕ → Arc} {m : ℕ → ℝ → ℝ} {z : Slow} (h : Approach p m z)
include h

theorem signals (s : ℝ) :
    Tendsto (fun t => (p t.1).weight (m t.1 t.2) t.2) (focus s) (𝓝 (z.signal s)) :=
  (observation_cd.continuous.tendsto _).comp (((h.x s).prodMk_nhds (h.y s)).prodMk_nhds
    (((h.speed s).div (h.w s) (h.live s).ne').ofReal.mul (h.axis s)))

theorem density_c : Continuous z.density := by
  have v := mean_c.comp (continuous_of_focus h.signals)
  simpa only [Function.comp_def,Slow.signal,observation_mean] using! v

theorem drift_limit {ε : ℕ → ℝ} (a : Tendsto ε atTop (𝓝 0)) {ex ey : ℕ → ℝ → ℝ}
    (d : ∀ n t, (p n).Follows (ε n) t (m n t) (ex n t) (ey n t))
    (r : ∀ n, (p n).Regular) (c : ∀ n, Continuous (m n))
    {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s)) (j : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y in u n..v n, ((m n y/(p n).w y:ℝ):ℂ)*(p n).remainder y)
      atTop (𝓝 (∫ y in s..t, z.density y)) := by
  have e (n : ℕ) : Continuous (fun x => (p n).weight (m n x) x) :=
    observation_cd.continuous.comp (((r n).cx.prodMk (r n).cy).prodMk
      ((Complex.continuous_ofReal.comp ((c n).div (r n).cw (fun x => ((r n).live x).ne'))).mul
        (spin_c.comp ((r n).cψ.const_mul 2))))
  have f := (h.rapid a d).integrate (fun n => (r n).cθ) e h.signals
    (continuous_of_focus h.signals) i j
  simpa only [Arc.weight_at,Slow.signal,observation_mean] using! f

end Approach

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Approach.signals
#print axioms ClosedSimilarity.Limits.Selected.Approach.density_c
#print axioms ClosedSimilarity.Limits.Selected.Approach.drift_limit

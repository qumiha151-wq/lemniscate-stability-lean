import SolitonClassification.Cycles.CenterSlope

/-! # A moving centered difference converges after quadratic rescaling -/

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

theorem centered_limit :
    Tendsto (fun n => c n^2 • centered G (x n) (h n) 1)
      atTop (𝓝 (curvature G z v)) := by
  let B := curvature G z v
  let f (n : ℕ) (t : ℝ) := c n^2 • centered G (x n) (h n) t-t^2 • B
  let g (n : ℕ) (t : ℝ) := c n^2 • centerSlope G (x n) (h n) t-(2*t) • B
  have r (t : ℝ) (_ : t∈Icc (0:ℝ) 1) : ∀ᶠ p in focus t, HasDerivAt (f p.1) (g p.1 p.2) p.2 := by
    have i : Tendsto (@Prod.fst ℕ ℝ) (focus t) atTop := tendsto_fst
    have j : Tendsto (@Prod.snd ℕ ℝ) (focus t) (𝓝 t) := tendsto_snd
    have q := j.smul (b.comp i)
    rw [smul_zero] at q
    have o := (s.of_le (by simp : 1≤(∞:WithTop ℕ∞))).eventually (by simp)
    have y := (a.comp i).add q
    have m := (a.comp i).sub q
    rw [add_zero] at y
    rw [sub_zero] at m
    filter_upwards [y.eventually o,m.eventually o] with ⟨n,u⟩ w k
    have D : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
      simpa using! (hasDerivAt_id' u).pow 2
    exact ((center_d (w.differentiableAt (by simp))
      (k.differentiableAt (by simp))).const_smul (c n^2)).sub (D.smul_const B)
  have e (t : ℝ) (_ : t∈Icc (0:ℝ) 1) :
      Tendsto (fun p => g p.1 p.2) (focus t) (𝓝 0) := by
    have u : Tendsto (@Prod.snd ℕ ℝ) (focus t) (𝓝 t) := tendsto_snd
    have y := (slope_limit s a b d t).sub ((u.const_mul 2).smul (tendsto_const_nhds (x:=B)))
    rwa [show (2*t) • curvature G z v-(2*t) • B=0 from sub_self _] at y
  have y := (segment_zero r e).add (tendsto_const_nhds (x:=B))
  simpa [f,B,centered,pairDiff] using y

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.centered_limit

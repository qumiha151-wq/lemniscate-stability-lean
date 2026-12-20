import SolitonClassification.Limits.VariableFrequency

/-! # The slow information needed to average the second-order integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

open Averaging

/-- Coordinate system for a slow limiting orbit. The complex entry records
the square of its stress direction, so no branch of the argument is needed. -/
structure Slow where
  x : ℝ → ℝ
  y : ℝ → ℝ
  w : ℝ → ℝ
  axis : ℝ → ℂ
  speed : ℝ → ℝ

structure Approach (p : ℕ → Arc) (m : ℕ → ℝ → ℝ) (z : Slow) : Prop where
  x : ∀ s, Tendsto (fun t => (p t.1).x t.2) (focus s) (𝓝 (z.x s))
  y : ∀ s, Tendsto (fun t => (p t.1).y t.2) (focus s) (𝓝 (z.y s))
  w : ∀ s, Tendsto (fun t => (p t.1).w t.2) (focus s) (𝓝 (z.w s))
  axis : ∀ s, Tendsto (fun t => spin (2*(p t.1).ψ t.2)) (focus s) (𝓝 (z.axis s))
  speed : ∀ s, Tendsto (fun t => m t.1 t.2) (focus s) (𝓝 (z.speed s))
  live : ∀ s, 0<z.w s
  forward : ∀ s, 0<z.speed s

namespace Approach
variable {p : ℕ → Arc} {m : ℕ → ℝ → ℝ} {z : Slow} (h : Approach p m z)
include h

theorem rapid {ε : ℕ → ℝ} (a : Tendsto ε atTop (𝓝 0)) {ex ey : ℕ → ℝ → ℝ}
    (d : ∀ n t, (p n).Follows (ε n) t (m n t) (ex n t) (ey n t)) :
    Rapid atTop (fun n => (p n).θ) := by
  apply of_ratio (s:=fun s => z.speed s*z.w s/√2) a
    (fun x => (div_pos (mul_pos (h.forward x) (h.live x)) (by positivity)).ne')
    (fun n t => (d n t).dθ)
  intro s
  have c : Continuous (fun q : ℝ × ℝ => fast q.1 q.2) := by unfold fast L;fun_prop
  have k := (c.tendsto _).comp ((h.x s).prodMk_nhds (h.y s))
  have u := shifted_sample (a.comp tendsto_fst) k (fun t => (p t.1).θ t.2)
  have i := ((h.speed s).mul ((h.w s).add u)).div_const (√2)
  rw [add_zero] at i
  refine i.congr fun t => ?_
  simp only [Function.comp_def,Arc.phaseSpeed,Arc.sample]
  have b := (d t.1 t.2).ep
  field_simp

end Approach

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Approach.rapid

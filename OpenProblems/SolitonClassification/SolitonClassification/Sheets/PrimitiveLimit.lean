import SolitonClassification.Sheets.IntegrateLimit

/-! # Transfer a moving derivative limit to a centered primitive -/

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

namespace LocalArc

theorem primitive_limit {F : ℕ → ℝ → ℝ} {G g : ℝ → ℝ}
    (d : ∀ᶠ n in atTop, Differentiable ℝ (F n)) (k : ∀ t, HasDerivAt G (g t) t)
    (c : Continuous g) (i : G 0=0)
    (h : ∀ t : ℝ, Tendsto (fun x => deriv (F x.1) x.2) (focus t) (𝓝 (g t)))
    (t : ℝ) :
    Tendsto (fun x => F x.1 x.2-F x.1 0) (focus t) (𝓝 (G t)) := by
  have r : deriv G=g := funext fun y => (k y).deriv
  have w : Differentiable ℝ G := fun x => (k x).differentiableAt
  have e := derivative_error d w (by rw [r];exact c) (by rw [r];exact h) t
  have l := e.add ((w.continuous.tendsto t).comp tendsto_snd)
  rw [zero_add] at l
  exact l.congr fun x => by rw [i,Function.comp_apply];ring

theorem add_origin {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {o : ℝ}
    (h : ∀ t, Tendsto (fun x => F x.1 x.2-F x.1 0) (focus t) (𝓝 (G t)))
    (u : Tendsto (fun n => F n 0) atTop (𝓝 o)) (I : Set ℝ) :
    Near F (fun t => G t+o) I := by
  intro t _
  exact ((h t).add (u.comp tendsto_fst)).congr fun x => sub_add_cancel _ _

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.primitive_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.add_origin

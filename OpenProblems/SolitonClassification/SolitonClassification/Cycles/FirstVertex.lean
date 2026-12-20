import SolitonClassification.Cycles.NearbyCrest

/-! # The first sampled point converges to the major-axis initial data -/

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

theorem ellipse_height {Y W : ℝ → ℂ} (e : Ellipse Y W) : ‖W 0‖=1 := by
  have q := congrArg (fun t : ℝ => t^2) (e.weight 0)
  simpa [radius,Real.sq_sqrt,weight_sq,angleFrom] using q

theorem launch_load {Y W : ℝ → ℂ} (e : Ellipse Y W) {σ : ℝ} (h : Ellipse.Signed Y W σ) :
    Y 0*conj (axis W 0)=(↑(σ*(-D*ratio Y)):ℂ)*Complex.I := by
  rw [h.2,e.initial,mul_assoc _ (↑D*axis W 0),mul_assoc (D:ℂ),Complex.mul_conj',
    axis_unit (e.live 0)]
  push_cast
  ring

theorem first_vertex {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) (e : Ellipse Y W)
    {σ : ℝ} (h : Ellipse.Signed Y W σ) (g : ∀ n, (p n).slow.Chart)
    {r : ℕ → ℝ} (l : Tendsto (fun n => (g n).time (r n)) atTop (𝓝 0)) :
    Tendsto (fun n => bodyAt (g n) (r n)) atTop (𝓝 (start σ (ratio Y) 1)) := by
  have k : Tendsto (fun n => (n,(g n).time (r n))) atTop (focus 0) := tendsto_id.prodMk l
  have u := (a.load_limit (e.live 0)).comp k
  rw [launch_load e h] at u
  have w := (a.norm 0).comp k
  rw [ellipse_height e] at w
  have b := w.sqrt
  rw [Real.sqrt_one] at b
  have x := ((Complex.continuous_re.tendsto _).comp u).div b one_ne_zero
  have y := ((Complex.continuous_im.tendsto _).comp u).div b one_ne_zero
  simpa [Function.comp_def,body_formula,start] using! (x.prodMk_nhds y).prodMk_nhds w

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.first_vertex

import SolitonClassification.Cycles.StrictRemainder

/-! # Propagate convergence from a single vertex and estimate successive increments -/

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

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [ProperSpace E] {F : P × E → Family.Data E} {a : P} {z : E}
    {p : ℕ → P} {k : ℕ → Index} {x : ℕ → ℕ → E}
    (s : ContDiffAt ℝ ∞ F (a,z)) (f : F (a,z) ⊤=z)
    (u : Tendsto p atTop (𝓝 a)) (v : Tendsto k atTop (𝓝 ⊤))
    (l : Tendsto (fun n => x n 0) atTop (𝓝 z))
    (step : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 z) →
      ∀ᶠ n in atTop, x n (i+1)=F (p n,x n i) (k n))

include s f u v l step

omit [ProperSpace E] in
theorem vertex (i : ℕ) : Tendsto (fun n => x n i) atTop (𝓝 z) := by
  induction i with
  | zero => exact l
  | succ i ih =>
    have g := (s.continuousAt.tendsto.comp (u.prodMk_nhds ih)).eval v
    rw [f] at g
    exact g.congr' ((step i ih).mono fun _ q => q.symm)

theorem increments {η : ℝ} (h : 0<η) (i : ℕ) :
    ∀ᶠ n in atTop, ‖(x n (i+2)-x n (i+1))-linearPart F (a,z) ⊤ (x n (i+1)-x n i)‖≤
      η*‖x n (i+1)-x n i‖ := by
  have r := vertex s f u v l step i
  have t := vertex s f u v l step (i+1)
  have b := v.prodMk_nhds ((u.prodMk_nhds t).prodMk_nhds (u.prodMk_nhds r))
  filter_upwards [b.eventually (strict_error s h),step i r,step (i+1) t] with n w m y
  have d := w rfl
  rw [←m,←y] at d
  exact d

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.vertex
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.increments

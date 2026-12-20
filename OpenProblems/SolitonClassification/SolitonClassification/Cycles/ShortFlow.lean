import SolitonClassification.Cycles.HalfCancellation

/-! # Divide a smooth local step by its short duration -/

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

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P} {p : ℕ → P} {J : ℕ → E → E} {V : E → E} {z : E} {c : ℕ → ℝ}

structure SmoothStep (H : P × E → E) (a : P) (p : ℕ → P) (z : E)
    (c : ℕ → ℝ) (J : ℕ → E → E) (V : E → E) : Prop where
  smooth : ContDiffAt ℝ ∞ H (a,z)
  base : (fun x => H (a,x)) =ᶠ[𝓝 z] V
  params : Tendsto p atTop (𝓝 a)
  eq : ∀ {x : ℕ → E}, Tendsto x atTop (𝓝 z) →
    ∀ᶠ n in atTop, c n • (J n (x n)-x n)=H (p n,x n)

variable {H : P × E → E} (u : SmoothStep H a p z c J V)
include u

theorem SmoothStep.limit {x : ℕ → E} (h : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => c n • (J n (x n)-x n)) atTop (𝓝 (V z)) := by
  have y := u.smooth.continuousAt.tendsto.comp (u.params.prodMk_nhds h)
  rw [←u.base.self_of_nhds]
  exact y.congr' ((u.eq h).mono fun _ k => k.symm)

theorem SmoothStep.differential (w : E) :
    fderiv ℝ H (a,z) (0,w)=fderiv ℝ V z w := by
  have d := (u.smooth.differentiableAt (by simp)).hasFDerivAt
  have e := (hasFDerivAt_const a z (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  rw [((d.comp z e).congr_of_eventuallyEq u.base.symm).fderiv]
  rfl

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.SmoothStep.differential

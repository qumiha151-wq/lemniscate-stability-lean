import SolitonClassification.Cycles.ThreeSamples

/-! # Eliminate the unknown Hessian by comparing stencils on the same orbit -/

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

variable {G : ℕ → E → E} {z : E} {A : E →L[ℝ] E} {B : E → E}
    {x y w : ℕ → E} {c : ℕ → ℝ} {v U : E}
    (q : Quadratic G z A B) (a : Tendsto x atTop (𝓝 z))
    (b : Tendsto y atTop (𝓝 z)) (d : Tendsto w atTop (𝓝 z))
    (u : Tendsto (fun n => c n • (y n-x n)) atTop (𝓝 v))

include q a b d u in
theorem Quadratic.same_acceleration
    (h : Tendsto (fun n => c n^2 • pairDiff (x n) (y n) (w n)) atTop (𝓝 U))
    (k : Tendsto (fun n => c n^2 • pairDiff (G n (x n)) (G n (y n)) (G n (w n)))
      atTop (𝓝 U)) : A U+B v=U :=
  tendsto_nhds_unique (q.propagate a b d u h) k

include q a b d u in
theorem Quadratic.balance [ProperSpace E] (s : Unipotent A)
    (k : Tendsto (fun n => c n^2 • (pairDiff (x n) (y n) (w n)+
      pairDiff (G n (x n)) (G n (y n)) (G n (w n)))) atTop (𝓝 (U+A U+B v))) :
    Tendsto (fun n => c n^2 • pairDiff (x n) (y n) (w n)) atTop (𝓝 U) := by
  have j : Function.Injective (1+A : E →L[ℝ] E) := by
    simpa [total] using total_injective s (by decide : 0<2)
  apply ((Carries.refl _).add (q.remainder a b d)).pull j
  have r := k.sub (q.centered a b u)
  simpa only [←smul_sub,add_sub_cancel_right,←add_sub_assoc,add_apply,one_apply_eq_self] using r


end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.Quadratic.balance

import SolitonClassification.Cycles.SecondTransport

/-! # Propagation of acceleration between three consecutive samples -/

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

include q a b d in
theorem Quadratic.remainder :
    Carries A (fun n => pairDiff (x n) (y n) (w n))
      (fun n => pairDiff (G n (x n)) (G n (y n)) (G n (w n))-
        centered (G n) (y n) (y n-x n) 1) := by
  have k := b.add (b.sub a)
  rw [sub_self,add_zero] at k
  have h := q.first d k
  simpa only [centered,pairDiff,one_smul,sub_sub_cancel,sub_sub_sub_cancel_right,
    sub_add_eq_sub_sub] using h

include q a b u in
theorem Quadratic.centered :
    Tendsto (fun n => c n^2 • Discrete.centered (G n) (y n) (y n-x n) 1)
      atTop (𝓝 (B v)) :=
  q.second b (by simpa using b.sub a) u

include q a b d u in
theorem Quadratic.propagate
    (h : Tendsto (fun n => c n^2 • pairDiff (x n) (y n) (w n)) atTop (𝓝 U)) :
    Tendsto (fun n => c n^2 • pairDiff (G n (x n)) (G n (y n)) (G n (w n)))
      atTop (𝓝 (A U+B v)) := by
  have t := ((q.remainder a b d).apply h).add (q.centered a b u)
  simpa only [smul_sub,sub_add_cancel] using t

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.Quadratic.propagate

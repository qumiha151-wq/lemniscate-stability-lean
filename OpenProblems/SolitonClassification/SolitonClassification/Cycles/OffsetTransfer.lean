import SolitonClassification.Cycles.HalfAcceleration

/-! # Propagate the opposite-phase displacement to arbitrary wave starts -/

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

variable {J K R : ℕ → E → E} {z u v w : E} {c : ℕ → ℝ} {L T A : E →L[ℝ] E}
    {x y : ℕ → E} {B : E → E}
    (p : Pulse J z c v L) (r : Pulse K u c w T)
    (a : Tendsto x atTop (𝓝 z)) (b : Tendsto y atTop (𝓝 z))
    (q : Quadratic R z A B)
    (g : Tendsto (fun n => R n (x n)) atTop (𝓝 u))
    (e : ∀ᶠ n in atTop, R n (J n (x n))=K n (R n (x n)) ∧
      R n (twice J n (x n))=twice K n (R n (x n)))

include p r a q g e

theorem transformed_velocity : A v=w := by
  apply tendsto_nhds_unique ((q.first (p.stays a) a).apply (p.step a))
  apply (r.step g).congr'
  filter_upwards [e] with n h
  rw [h.1]

theorem transformed_acceleration : A (L v)+B v=T w := by
  apply tendsto_nhds_unique (q.propagate a (p.stays a) (p.stays (p.stays a))
    (p.step a) (p.acceleration a))
  apply (r.acceleration g).congr'
  filter_upwards [e] with n h
  rw [h.1,←h.2]
  rfl

include b in
theorem transported_offset (l : Tendsto (fun n => c n • (y n-x n)) atTop (𝓝 ((1/2:ℝ) • v)))
    (t : Tendsto (fun n => c n^2 • pairDiff (x n) (y n) (J n (x n)))
      atTop (𝓝 ((1/4:ℝ) • L v))) :
    Tendsto (fun n => c n • (R n (y n)-R n (x n))) atTop (𝓝 ((1/2:ℝ) • w)) ∧
    Tendsto (fun n => c n^2 • pairDiff (R n (x n)) (R n (y n)) (K n (R n (x n))))
      atTop (𝓝 ((1/4:ℝ) • T w)) := by
  have i := (q.first b a).apply l
  rw [map_smul,transformed_velocity p r a q g e] at i
  refine ⟨i,?_⟩
  have j := q.propagate a b (p.stays a) l t
  rw [map_smul,q.scale,show (1/2:ℝ)^2=1/4 by norm_num,←smul_add,
    transformed_acceleration p r a q g e] at j
  apply j.congr'
  filter_upwards [e] with n h
  rw [h.1]

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.transported_offset

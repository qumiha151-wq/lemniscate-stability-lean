import SolitonClassification.Cycles.HalfStep

/-! # Second-order splitting for two turns whose combined offset is one wave -/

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

variable {J G : ℕ → E → E} {z v : E} {c : ℕ → ℝ} {L A : E →L[ℝ] E}
    {x : ℕ → E} {B : E → E} (p : Pulse J z c v L) (a : Tendsto x atTop (𝓝 z))
    (q : Quadratic G z A B) (s : Unipotent A)
    (g : Tendsto (fun n => G n (x n)) atTop (𝓝 z))
    (e : ∀ᶠ n in atTop, HalfStep (G n) (J n) (x n))

include p a q s g e

theorem half_acceleration [ProperSpace E] :
    Tendsto (fun n => c n^2 • pairDiff (x n) (G n (x n)) (J n (x n)))
      atTop (𝓝 ((1/4:ℝ) • L v)) := by
  have o := half_lead p a q s g e
  refine q.balance a g (p.stays a) o s ?_
  have k : (1/4:ℝ) • L v+A ((1/4:ℝ) • L v)+B ((1/2:ℝ) • v)=L ((1/2:ℝ) • v) := by
    rw [q.scale,map_smul,map_smul,
      show B v=L v-A (L v) from eq_sub_of_add_eq' (hessian_constraint p a q g e)]
    module
  rw [k]
  apply (p.slope a g o).congr'
  filter_upwards [e] with n r
  simp only [pairDiff,r.closes,r.next]
  congr 1
  abel

theorem half_offset [ProperSpace E] :
    Tendsto (fun n => c n^2 • ((G n (x n)-x n)-(1/2:ℝ) • (J n (x n)-x n)))
      atTop (𝓝 ((-1/8:ℝ) • L v)) := by
  have t := (tendsto_const_nhds (x:=(-1/2:ℝ))).smul (half_acceleration p a q s g e)
  rw [smul_smul,show (-1/2:ℝ)*(1/4)= -1/8 by norm_num] at t
  apply t.congr
  intro n
  dsimp [pairDiff]
  module

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.half_acceleration
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.half_offset

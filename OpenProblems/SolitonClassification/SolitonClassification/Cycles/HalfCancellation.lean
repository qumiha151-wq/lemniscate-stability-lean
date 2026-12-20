import SolitonClassification.Cycles.ComposedPulse

/-! # The offset is half the difference of the two locally launched half waves -/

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

variable {J K : ℕ → E → E} {z v : E} {c : ℕ → ℝ} {L : E →L[ℝ] E}
    {x y : ℕ → E} (p : Pulse J z c v L) (q : Pulse K z c v L)
    (a : Tendsto x atTop (𝓝 z))

def offset (J K : ℕ → E → E) (x y : ℕ → E) (n : ℕ) :=
  J n (x n)-y n-(1/2:ℝ) • (J n (x n)-K n (x n))

include p q a in
theorem cancel (b : Tendsto (fun n => c n^2 • pairDiff (x n) (y n) (after K J n (x n)))
    atTop (𝓝 ((1/4:ℝ) • ((L+L : E →L[ℝ] E) (v+v))))) :
    Tendsto (fun n => c n^2 • offset J K x y n) atTop (𝓝 0) := by
  have k := q.slope a (p.stays a) (p.step a)
  have d := (tendsto_const_nhds (x:=(1/2:ℝ))).smul (b.sub k)
  have g : (1/4:ℝ) • ((L+L : E →L[ℝ] E) (v+v))=L v := by
    rw [add_apply,map_add]
    module
  rw [g,sub_self,smul_zero] at d
  apply d.congr
  intro n
  simp only [pairDiff,after,offset]
  module

include p q a in
theorem cancel_projected {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E →L[ℝ] F)
    (b : Tendsto (fun n => c n^2 • pairDiff (x n) (y n) (after K J n (x n)))
      atTop (𝓝 ((1/4:ℝ) • ((L+L : E →L[ℝ] E) (v+v)))))
    {W : F} (k : Tendsto (fun n => c n^2 • U (J n (x n)-K n (x n))) atTop (𝓝 W)) :
    Tendsto (fun n => c n^2 • U (J n (x n)-y n)) atTop (𝓝 ((1/2:ℝ) • W)) := by
  have d := ((U.continuous.tendsto _).comp (cancel p q a b)).add
    ((tendsto_const_nhds (x:=(1/2:ℝ))).smul k)
  rw [map_zero,zero_add] at d
  apply d.congr
  intro n
  simp only [Function.comp_apply,offset,map_smul,map_sub]
  module

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.cancel_projected

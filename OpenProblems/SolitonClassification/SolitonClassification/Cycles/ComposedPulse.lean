import SolitonClassification.Cycles.OffsetTransfer

/-! # The first variation of two successive short motions -/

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

variable {J K : ℕ → E → E} {z v w : E} {c : ℕ → ℝ} {L T : E →L[ℝ] E}

def after (K J : ℕ → E → E) (n : ℕ) (x : E) := K n (J n x)

theorem Pulse.comp (q : Pulse K z c w T) (p : Pulse J z c v L) :
    Pulse (after K J) z c (v+w) (L+T) := by
  refine ⟨fun h => q.stays (p.stays h),?_,?_⟩
  · intro x a
    simpa only [←smul_add,sub_add_sub_cancel'] using! (p.step a).add (q.step (p.stays a))
  intro x y u a b j
  have e := ((p.step b).sub (p.step a)).add j
  simp only [←smul_sub,←smul_add,sub_self,zero_add] at e
  have k : Tendsto (fun n => c n • (J n (y n)-J n (x n))) atTop (𝓝 u) := by
    apply e.congr
    intro n
    congr 1
    abel
  apply ((p.slope a b j).add (q.slope (p.stays a) (p.stays b) k)).congr
  intro n
  rw [←smul_add,after,after]
  congr 1
  abel

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.Pulse.comp

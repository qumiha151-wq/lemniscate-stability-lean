import SolitonClassification.Cycles.AccelerationLaw

/-! # A one-wave displacement and its limiting first variation -/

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

structure Pulse (J : ℕ → E → E) (z : E) (c : ℕ → ℝ) (v : E) (L : E →L[ℝ] E) : Prop where
  stays : ∀ {x : ℕ → E}, Tendsto x atTop (𝓝 z) →
    Tendsto (fun n => J n (x n)) atTop (𝓝 z)
  step : ∀ {x : ℕ → E}, Tendsto x atTop (𝓝 z) →
    Tendsto (fun n => c n • (J n (x n)-x n)) atTop (𝓝 v)
  slope : ∀ {x y : ℕ → E} {u : E}, Tendsto x atTop (𝓝 z) → Tendsto y atTop (𝓝 z) →
    Tendsto (fun n => c n • (y n-x n)) atTop (𝓝 u) →
    Tendsto (fun n => c n^2 • ((J n (y n)-y n)-(J n (x n)-x n))) atTop (𝓝 (L u))

def twice (J : ℕ → E → E) (n : ℕ) (x : E) := J n (J n x)

variable {J : ℕ → E → E} {z v : E} {c : ℕ → ℝ} {L : E →L[ℝ] E}
    {x : ℕ → E} (p : Pulse J z c v L) (a : Tendsto x atTop (𝓝 z))

include p a in
theorem Pulse.acceleration :
    Tendsto (fun n => c n^2 • pairDiff (x n) (J n (x n)) (twice J n (x n)))
      atTop (𝓝 (L v)) :=
  p.slope a (p.stays a) (p.step a)

include p a in
theorem Pulse.iterated (k : ℕ) :
    Tendsto (fun n => (J n)^[k] (x n)) atTop (𝓝 z) ∧
    Tendsto (fun n => c n • ((J n)^[k] (x n)-x n)) atTop (𝓝 ((k:ℝ) • v)) := by
  induction k with
  | zero => simpa using a
  | succ k ih =>
    simp only [Function.iterate_succ_apply',Nat.cast_succ,add_smul,one_smul]
    refine ⟨p.stays ih.1,?_⟩
    simpa only [←smul_add,sub_add_sub_cancel'] using ih.2.add (p.step ih.1)

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.Pulse.iterated

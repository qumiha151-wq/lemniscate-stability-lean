import SolitonClassification.Cycles.EndpointTransport

/-! # The finite sum of linearized increments recovers a full displacement -/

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

def total (A : E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => 0
  | n+1 => 1+A*total A n

def inc (x : ℕ → ℕ → E) (i : ℕ) (n : ℕ) := x n (i+1)-x n i

variable {A : E →L[ℝ] E} {x : ℕ → ℕ → E}

theorem telescope (e : ∀ i, Carries A (inc x i) (inc x (i+1))) (d i : ℕ) :
    Carries (total A d) (inc x i) (fun n => x n (i+d)-x n i) := by
  induction d generalizing i with
  | zero =>
    intro φ _ c u _
    simp [total]
  | succ d ih =>
    rw [total]
    have h := (ih (i+1)).comp (e i)
    have b (k : ℕ) : total A k*A=A*total A k := by
      induction k with
      | zero => simp [total]
      | succ k r => rw [total,add_mul,mul_add,one_mul,mul_one,mul_assoc,r]
    rw [b] at h
    apply ((Carries.refl _).add h).congr
    refine Eventually.of_forall fun n => ?_
    dsimp only [inc]
    rw [show i+1+d=i+d.succ by omega]
    abel

theorem total_fixed {v : E} (h : A v=v) (d : ℕ) :
    total A d v=(d:ℝ) • v := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    simp [total,ih,h,add_smul,add_comm]

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.telescope

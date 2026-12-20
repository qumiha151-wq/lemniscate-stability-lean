import SolitonClassification.Cycles.TelescopingSheets

/-! # Sums of iterates of a unipotent derivative have trivial kernel -/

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

def Unipotent (A : E →L[ℝ] E) := ∀ x, ∃ k : ℕ, ((A-1)^k) x=0

variable {A : E →L[ℝ] E} {d : ℕ}

theorem total_commutes (x : E) (n : ℕ) : total A n (A x)=A (total A n x) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih]

theorem total_kernel (h : 0<d) (k : ℕ) (x : E) (e : ((A-1)^k) x=0)
    (w : total A d x=0) : x=0 := by
  induction k generalizing x with
  | zero => simpa using e
  | succ k ih =>
    have t : A x-x=0 := ih _ (by simpa [pow_succ] using e)
      (by rw [map_sub,total_commutes,w,map_zero,sub_zero])
    rw [total_fixed (sub_eq_zero.mp t)] at w
    exact (smul_eq_zero.mp w).resolve_left (by positivity)

theorem total_injective (s : Unipotent A) (h : 0<d) :
    Function.Injective (total A d) := by
  intro x y w
  obtain ⟨k,e⟩ := s (x-y)
  exact sub_eq_zero.mp (total_kernel h k _ e (by rw [map_sub,w,sub_self]))

theorem inc_limit [ProperSpace E] {x : ℕ → ℕ → E} {v : E} {c : ℕ → ℝ}
    (s : Unipotent A) (h : 0<d)
    (e : ∀ i, Carries A (inc x i) (inc x (i+1))) (j : A v=v)
    (l : Tendsto (fun n => c n • (x n d-x n 0)) atTop (𝓝 ((d:ℝ) • v))) :
    Tendsto (fun n => c n • (x n 1-x n 0)) atTop (𝓝 v) := by
  apply (telescope e d 0).pull (total_injective s h)
  simpa only [zero_add,total_fixed j] using l

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.inc_limit

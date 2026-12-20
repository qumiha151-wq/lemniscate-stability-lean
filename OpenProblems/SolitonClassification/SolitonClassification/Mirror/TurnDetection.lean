import SolitonClassification.Mirror.DefectSelection

/-! # Detecting the exact integer half-turn by the two real endpoint equations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def angleGoal (σ : ℝ) (n : ℕ) := σ*(n*π)
def Closes (σ : ℝ) (n j : ℕ) (t H : ℝ) (z : ℝ → State) :=
  Hits (σ*t) H j z ∧ rotation z=angleGoal σ n

theorem sin_goal {σ : ℝ} (h : Sign σ) (n : ℕ) : sin (angleGoal σ n)=0 := by
  rcases h with rfl|rfl <;> simp [angleGoal,sin_nat_mul_pi]

theorem isolate {x y : ℝ} (p : sin x=0) (q : sin y=0) (k : |x-y|<π) : x=y := by
  have h : sin (x-y)=0 := by rw [sin_sub,p,q];ring
  obtain ⟨i,j⟩ := abs_lt.mp k
  rcases lt_trichotomy (x-y) 0 with b|b|b
  · exact ((sin_neg_of_neg_of_neg_pi_lt b i).ne h).elim
  · exact sub_eq_zero.mp b
  exact ((sin_pos_of_pos_of_lt_pi b j).ne' h).elim

variable {σ t H : ℝ} {n j : ℕ} {z : ℝ → State} (h : Sign σ)
include h

theorem Closes.defect_zero (c : Closes σ n j t H z) (b : 0<j) : (z 1).2.2=0 := by
  have y := c.1.correction b
  rw [show 2*(z 1).2.1.2=angleGoal σ n from c.2,sin_goal h,zero_mul,eq_comm] at y
  exact (mul_eq_zero.mp y).resolve_left (sq_pos_of_pos (c.1.ep b)).ne'

theorem detect (k : Hits (σ*t) H j z) (b : 0<j)
    (v : (z 1).2.2=0) (w : Hits.realEnd j H (z 1)≠0)
    (u : |rotation z-angleGoal σ n|<π) : Closes σ n j t H z := by
  have y := k.correction b
  rw [v,mul_zero] at y
  exact ⟨k,isolate ((mul_eq_zero.mp y).resolve_right w) (sin_goal h n) u⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Closes.defect_zero
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.detect

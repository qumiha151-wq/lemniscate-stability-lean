import SolitonClassification.Reflection.OneLapWindow

/-! # Propagating an approximation with a bounded error per lap -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

open Axes
variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

omit s in
theorem walk {f : ℝ → ℝ} {ε d : ℝ} (h : ∀ t∈Icc (-1:ℝ) 1, f t<ε)
    (u : ∀ t : ℝ, |f (t+2)-f t|≤d) (n : ℕ) (x : ℝ) (b : |x|≤1+2*(n:ℝ)) :
    f x<ε+n*d := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero] at *
    exact h x (abs_le.mp b)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    rw [Nat.cast_succ] at b
    have d₀ := (abs_nonneg _).trans (u 0)
    obtain ⟨l,r⟩ := abs_le.mp b
    by_cases v : |x|≤1+2*(n:ℝ)
    · exact (ih x v).trans_le (le_add_of_nonneg_right d₀)
    rw [abs_le,not_and_or] at v
    rcases v with w|w
    · have z := ih (x+2) (abs_le.mpr ⟨by linarith,by linarith⟩)
      linarith [(abs_le.mp (u x)).1]
    have z := ih (x-2) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have y := (abs_le.mp (u (x-2))).2
    rw [sub_add_cancel] at y
    linarith

theorem loss : Tendsto (fun j => ‖spin (P j).turn+1‖*D) atTop (𝓝 0) := by
  have h := (((spin_c.tendsto π).comp (rotation_limit s)).add_const 1).norm.mul_const D
  simpa only [spin_pi,neg_add_cancel,norm_zero,zero_mul,Function.comp_def] using h

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.walk
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.loss

import SolitonClassification.Cycles.WaveDivisibility

/-! # Primitivity forces the support multiplicity to be coprime to the winding -/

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

variable {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d)
include h

theorem index_coprime {N M : ℕ} (f : First p) (c : Mirror.Counted N M p) :
    Nat.Coprime N d := by
  let g := N.gcd d
  have i : 0<g := Nat.gcd_pos_of_pos_right N h.pos
  have u : g ∣ d := Nat.gcd_dvd_right _ _
  have w : g ∣ N := Nat.gcd_dvd_left _ _
  change g=1
  by_contra e
  have y : 0<d/g := Nat.div_pos (Nat.le_of_dvd h.pos u) i
  apply h.no_collision f y (Nat.div_lt_self h.pos (by omega : 1<g))
  obtain ⟨σ,v,r⟩ := c.signed
  have a : ((d/g:ℕ):ℝ)*angleAtLength p L=σ*((N/g:ℕ):ℝ)*(2*π) := by
    apply mul_left_cancel₀ (show (g:ℝ)≠0 by positivity)
    have j : (g:ℝ)*((d/g:ℕ):ℝ)=d := by exact_mod_cast Nat.mul_div_cancel' u
    have k : (g:ℝ)*((N/g:ℕ):ℝ)=N := by exact_mod_cast Nat.mul_div_cancel' w
    rw [←mul_assoc,j,←repeated_angle h,r]
    linear_combination -(σ*(2*π))*k
  rw [power,power,a,Nat.cast_zero,zero_mul,spin_zero,eq_comm,spin_integral]
  rcases v with rfl|rfl
  · exact ⟨↑(N/g),by rw [one_mul,Int.cast_natCast]⟩
  exact ⟨-↑(N/g),by rw [neg_one_mul,Int.cast_neg,Int.cast_natCast]⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.index_coprime

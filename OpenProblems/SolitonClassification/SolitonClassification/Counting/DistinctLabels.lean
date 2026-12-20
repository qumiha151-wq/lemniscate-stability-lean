import SolitonClassification.Counting.RoundedTurn

/-! # Coprimality makes the labels distinct and singles out the half turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

variable {N M k j : ℕ}

theorem residue_inj (b : Nat.Coprime N M) (u : k<N) (v : j<N)
    (h : residue N M k=residue N M j) : k=j := by
  have i : 0<N := by omega
  apply Nat.ModEq.eq_of_lt_of_lt _ u v
  apply Nat.ModEq.cancel_right_of_coprime b
  apply Nat.ModEq.add_right_cancel' (residue N M k)
  rw [←exact_advance _ _ _ i,h,←exact_advance _ _ _ i]
  simp [Nat.ModEq]

theorem half_identified (b : Nat.Coprime N M) (u : k<N)
    (w : 2*residue N M k=N) : 2*k=N ∧ 2*advance N M k=M+1 := by
  have i : 0<N := by omega
  have j : 0<k := by
    by_contra! p
    have y : k=0 := by omega
    rw [y,zero_residue] at w
    omega
  have e : N*(2*advance N M k)=2*k*M+N := by
    rw [mul_left_comm,exact_advance _ _ _ i,mul_add,w,mul_assoc 2 k M]
  have d : N ∣ 2*k := b.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_left (dvd_refl N)).mpr
    (by rw [←e];exact dvd_mul_right ..))
  have g : 2*k=N := Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega)
  rw [g,←Nat.mul_succ] at e
  exact ⟨g,Nat.eq_of_mul_eq_mul_left i e⟩

def fitsLabel (N r : ℕ) (x : ℝ) := |N*label x-r|<1/2

theorem unique_fit {r j : ℕ} {x : ℝ} (a : fitsLabel N r x) (b : fitsLabel N j x) : r=j := by
  obtain ⟨a₁,a₂⟩ := abs_lt.mp a
  have h : (r:ℝ)<(j:ℝ)+1 := by linarith [ (abs_lt.mp b).2 ]
  have k : (j:ℝ)<(r:ℝ)+1 := by linarith [ (abs_lt.mp b).1 ]
  have u : r<j+1 := by exact_mod_cast h
  have v : j<r+1 := by exact_mod_cast k
  omega

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.residue_inj
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.half_identified
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.unique_fit

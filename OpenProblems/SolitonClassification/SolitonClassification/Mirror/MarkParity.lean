import SolitonClassification.Mirror.MarkedLaps

/-! # One or two support laps and the parity of the opposite mark -/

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

def copies (M : ℕ) := if Even M then 2 else 1
def oscillations (M : ℕ) := if Even M then M/2 else M
def quarters (N M : ℕ) := if Even M then N else 2*N

theorem oscillations_large : Tendsto oscillations atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2*k)] with M h
  unfold oscillations
  split <;> omega

theorem parity {N M : ℕ} (c : Nat.Coprime N M) :
    M=oscillations M*copies M ∧ copies M*quarters N M=2*N ∧
    Nat.Coprime (quarters N M) (oscillations M) ∧
    (Odd (quarters N M) ↔ Even M) ∧
    (Odd (quarters N M) ∨ Odd (oscillations M)) := by
  by_cases k : Even M
  · have b : Odd N := Nat.coprime_two_right.mp
      (c.of_dvd_right (even_iff_two_dvd.mp k))
    have e : M/2*2=M := by rw [Nat.div_mul_cancel (even_iff_two_dvd.mp k)]
    have f : Nat.Coprime N (M/2) := c.of_dvd_right ⟨2,e.symm⟩
    simp [copies,oscillations,quarters,k,b,e]
    exact f
  have t := Nat.not_even_iff_odd.mp k
  have i := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr t,c⟩
  have b := Nat.not_odd_iff_even.mpr (even_two_mul N)
  simp [copies,oscillations,quarters,k,t,b]
  exact i

def combine (U V : ℕ → Journey) (M : ℕ) :=
  if Even M then V (oscillations M) else U (oscillations M)

theorem switch {U V : ℕ → Journey} {F : ℕ → ℕ → ℕ → ℕ → Journey → Prop} {N : ℕ}
    (b : ∀ᶠ j in atTop, ∀ M, M=j*1 → Nat.Coprime N M → F M (2*N) j 1 (U j))
    (c : ∀ᶠ j in atTop, ∀ M, M=j*2 → Nat.Coprime N M → F M N j 2 (V j)) :
    ∀ᶠ M in atTop, Nat.Coprime N M →
      F M (quarters N M) (oscillations M) (copies M) (combine U V M) := by
  filter_upwards [oscillations_large.eventually b,oscillations_large.eventually c] with M h v k
  have y := (parity k).1
  unfold combine quarters copies
  unfold copies at y
  split
  · rename_i e;rw [if_pos e] at y;exact v M y k
  rename_i e;rw [if_neg e] at y;exact h M y k

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.parity
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.switch

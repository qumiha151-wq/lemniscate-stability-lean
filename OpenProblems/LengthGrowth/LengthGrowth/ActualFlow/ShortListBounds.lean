import LengthGrowth.ActualFlow.ShortCoefficients
import LengthGrowth.ActualFlow.ShortSigned

/-! Computable signed enclosures directly from integer coefficient lists.
The constant term always contributes exactly and the tail can be empty. -/

namespace LengthGrowth.RotatingFront.Short.Packed
open Signed

def listLo (l : List ℤ) : ℤ := l.headD 0 + (l.tail.map (fun a => min a 0)).sum

def listHi (l : List ℤ) : ℤ := l.headD 0 + (l.tail.map (fun a => max a 0)).sum

def listMag (l : List ℤ) (b : ℤ) : ℤ := max |listLo l - b| |listHi l - b|

def listFloor (l : List ℤ) : ℤ := max 0 (max (listLo l) (-listHi l))

private theorem padded_sum (g : ℤ → ℤ) (hg : g 0 = 0) {n : ℕ} {l : List ℤ}
    (h : l.length ≤ n) :
    (∑ i ∈ Finset.range n, g (l[i]?.getD 0)) = (l.map g).sum := by
  induction n generalizing l with
  | zero =>
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    simp [hl]
  | succ n ih =>
    cases l with
    | nil => simp [hg]
    | cons a l =>
      have hl : l.length ≤ n := Nat.le_of_succ_le_succ h
      rw [Finset.sum_range_succ', add_comm]
      simpa only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        List.map_cons, List.sum_cons] using congrArg (g a + ·) (ih hl)

private theorem signed_sum (g : ℤ → ℤ) (hg : g 0 = 0) {l : List ℤ} (h : l.length ≤ 57) :
    (decode l).coeff 0 + (∑ i ∈ Finset.range 56, g ((decode l).coeff (i+1))) =
      l.headD 0 + (l.tail.map g).sum := by
  simp only [decode_coeff]
  cases l with
  | nil => simp [hg]
  | cons a l =>
    have hl : l.length ≤ 56 := Nat.le_of_succ_le_succ h
    exact congrArg (a + ·) (padded_sum g hg hl)

theorem decode_lo {l : List ℤ} (h : l.length ≤ 57) :
    lo 56 (decode l) = listLo l :=
  signed_sum (fun a => min a 0) (by simp) h

theorem decode_hi {l : List ℤ} (h : l.length ≤ 57) :
    hi 56 (decode l) = listHi l :=
  signed_sum (fun a => max a 0) (by simp) h

theorem decode_magp {l : List ℤ} (h : l.length ≤ 57) (b : ℤ) :
    magp 56 (decode l) b = listMag l b := by
  rw [magp, decode_lo h, decode_hi h, listMag]

theorem decode_floorp {l : List ℤ} (h : l.length ≤ 57) :
    floorp 56 (decode l) = listFloor l := by
  rw [floorp, decode_lo h, decode_hi h, listFloor]

#print axioms decode_lo
#print axioms decode_hi
#print axioms decode_magp
#print axioms decode_floorp

end LengthGrowth.RotatingFront.Short.Packed

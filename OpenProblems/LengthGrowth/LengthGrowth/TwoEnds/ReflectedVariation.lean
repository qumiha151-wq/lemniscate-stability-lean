import LengthGrowth.TwoEnds.ClassicalEstimate

/-! # Direct reflection identity for the variation with no fourth derivative hypotheses -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

open LengthGrowth.Inflections
variable {u v : ℝ → ℝ}

variable {d : LowJet} {g : H}

theorem reflect_variation (u v : ℝ → ℝ) (s : ℝ) :
    Quarter.variation (reverseK u) (reverseV v) s = Quarter.variation u v (-s) := by
  let f := fun r => (deriv (deriv u) r + u r^3) * v r
  have e : (fun r => (deriv (deriv (reverseK u)) r + (reverseK u r)^3) * reverseV v r) =
      fun r => -(f (-r)) := by
    funext r
    rw [reverse_first,reverse_second]
    unfold f reverseK reverseV
    ring
  unfold Quarter.variation
  rw [e,intervalIntegral.integral_neg,reverse_integral f,neg_neg,reverse_first,reverse_second]
  unfold f reverseK reverseV
  ring

theorem reflect_linear (u v : ℝ → ℝ) (s : ℝ) :
    anchoredLinear (reverseK u) (reverseV v) s = anchoredLinear u v (-s) := by
  have e : G (reverseK u) s = -G u (-s) := by
    have k := reverse_G u s
    rw [anchoredG,anchoredG,reverse_first] at k
    simp only [reverseK,reverseV,neg_zero] at k ⊢
    linarith
  unfold anchoredLinear linearized
  rw [e,reflect_variation,reverse_first,reverse_second,reverse_second,reverse_first,
    reverse_second,reverse_first]
  simp only [reverseK,reverseV,neg_zero]
  ring

def signedDiff (a : Profile) (m l : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  anchoredLinear (joinedCut a m l) v x - anchoredLinear a.k v x

theorem signed_pos (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) (v : ℝ → ℝ)
    (hs : 0 ≤ s) : signedDiff a m l v s = discrepancy a l v s := by
  rw [signedDiff,discrepancy,(agree_pos h hm hl).linear v hs]

theorem signed_neg (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) (v : ℝ → ℝ)
    (hs : 0 ≤ s) : signedDiff a m l v (-s) = discrepancy a m (reverseV v) s := by
  have k : reverseK a.k = a.k := funext fun x => by rw [reverseK,(h.parity x).1,neg_neg]
  rw [signedDiff,← reflect_linear,← reflect_linear a.k,reverse_cut h hm hl,k]
  exact signed_pos h hl hm (reverseV v) hs

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.reflect_linear
#print axioms LengthGrowth.TwoEnds.Cut.signed_pos
#print axioms LengthGrowth.TwoEnds.Cut.signed_neg

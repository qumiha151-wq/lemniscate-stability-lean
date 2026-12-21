import LengthGrowth.TwoEnds.FluxTrace

/-! # Primitive variations of the two oriented arms -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Chart
namespace Wing
variable (P : Wing l a.w η C)

def first (x : Sources) (t s : ℝ) :=
  linearPart (truncated a (lengthAt l a.w t)) (P.low x 0 t) (P.low x 1 t) s

def pairTerm (x : Sources) (t s : ℝ) :=
  purePart (truncated a (lengthAt l a.w t)) (P.low x 0 t) (P.low x 1 t)
    (lengthAt l a.w t) (P.move x t) s

def boundaryTerm (x : Sources) (t s : ℝ) :=
  outerPart (truncated a (lengthAt l a.w t)) (P.low x 0 t) (P.low x 1 t)
    (lengthAt l a.w t) (P.move x t) s

def rest (x : Sources) (t s : ℝ) := P.pairTerm x t s + P.boundaryTerm x t s

def variation (x : Sources) (t s : ℝ) := P.first x t s + P.rest x t s

def full (x : Sources) (t s : ℝ) :=
  flux (truncated a (lengthAt l a.w t)) (P.low x 0 t) (P.low x 1 t)
    (lengthAt l a.w t) (P.move x t) s

theorem split (h : Matching.Front a) (hl : 1 ≤ l) (x : Sources)
    (ht : 0 ≤ t) (hb : |P.move x t| * Join.bound ≤ 1/2)
    (hs : s ∈ Icc 0 (lengthAt l a.w t)) :
    P.full x t s = anchoredG (truncated a (lengthAt l a.w t)) s + P.variation x t s := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have d (r : ℝ) (hr : r ∈ Ioo 0 s) :
      HasDerivAt (P.low x 0 t) (P.low x 1 t r) r :=
    (P.derivative hl hw x ht ⟨hr.1.le,hr.2.le.trans hs.2⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
  rw [full,Chart.identity h (hl.trans (length_min hw _ _)) hb
    (P.low_cont x 0 t) (P.low_cont x 1 t) d hs.1,variation,first,rest,pairTerm,boundaryTerm]
  abel

theorem first_end (h : Matching.Front a) (hl : 1 ≤ l) (x : Sources) (ht : 0 ≤ t) :
    P.first x t (lengthAt l a.w t) =
      -P.sign * (gamma a (lengthAt l a.w t) (exp (-η*t) • P.path t x)).re := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have r := hl.trans (length_min hw l t)
  rw [first, gamma_scale h r]
  unfold low
  rw [Chart.endpoint a (P.on hl hw x ht) r, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.split
#print axioms LengthGrowth.TwoEnds.Motion.Wing.first_end

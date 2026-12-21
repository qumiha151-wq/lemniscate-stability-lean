import LengthGrowth.TwoEnds.JetReadings

/-! # The weak spatial row in physical, oriented variables -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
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

def raw (x : Sources) (t s : ℝ) (i : Fin 5) := (P.space x).1 i t s

def linearOp (x : Sources) (t s : ℝ) :=
  applyJet (-a.w) (P.raw x t s) +
    exactPart a (lengthAt l a.w t) (lowField (P.space x).1 t) s

def timeRow (x : Sources) (t s : ℝ) :=
  P.sign * exp (-η*t) * ((P.space x).2 t s).re

theorem linear_ae (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) :
    ∀ᵐ t ∂half, ∀ᵐ s ∂half, s < lengthAt l a.w t →
      P.sign * exp (-η*t) * (P.linearOp x t s).re =
        P.lin x t s (P.jet x t s) := by
  filter_upwards [P.follows_ae x,half_pos] with t p ht
  filter_upwards [P.row_reading hl hw x ht.le p 0,P.row_reading hl hw x ht.le p 1,half_pos]
    with s u v hs b
  have e (i : Fin 3) : P.path t x i s = P.raw x t s (lowIndex i) := by
    rw [p]
    rfl
  rw [linearOp,← p]
  exact linear_row a (hl.trans (length_min hw _ _)) ⟨hs.le,b.le⟩
    (P.on hl hw x ht.le) e (u b) (v b) (P.sign * exp (-η*t))

theorem inhomogeneous (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources)
    {g : Forcing} (e : ArmEquality a l g (P.space x)) :
    ∀ᵐ t ∂half, ∀ᵐ s ∂half, s < lengthAt l a.w t →
      P.timeRow x t s - P.lin x t s (P.jet x t s) =
        P.sign * exp (-η*t) * (g t s).re := by
  filter_upwards [e,P.linear_ae hl hw x] with t f j
  filter_upwards [f,j] with s i q b
  have r : (P.space x).2 t s - P.linearOp x t s = g t s := i b
  rw [timeRow,← q b,← r,Complex.sub_re,mul_sub]

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.linear_ae
#print axioms LengthGrowth.TwoEnds.Motion.Wing.inhomogeneous

import LengthGrowth.TwoEnds.GridWeight

/-! # Exact arclength and speed of a reference arm at fixed unit coordinate -/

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

open Grid

def panel (x : Sources) : Panel :=
  ⟨P.sign,lengthAt l a.w,a.w,P.move x,P.predicted x⟩

def armLength (x : Sources) (t : ℝ) := lengthAt l a.w t + P.move x t
def armSpeed (x : Sources) (t : ℝ) := a.w + P.predicted x t

theorem panel_place (x : Sources) (t u : ℝ) (h : 1 ≤ lengthAt l a.w t) :
    (P.panel x).X t u = P.place x t (lengthAt l a.w t*u) := by
  have j := (zero_lt_one.trans_le h).ne'
  simp only [Panel.X,panel,place,coord,Chart.tail,cutoff,mul_div_cancel_left₀ _ j]

theorem panel_jac (x : Sources) (t u : ℝ) (h : 1 ≤ lengthAt l a.w t) :
    (P.panel x).J t u = lengthAt l a.w t * P.J x t (lengthAt l a.w t*u) := by
  have j := (zero_lt_one.trans_le h).ne'
  simp only [Panel.J,panel,J,jac,change,cutoff_deriv,mul_div_cancel_left₀ _ j,iteratedDeriv_one]
  field_simp
  ring

theorem panel_speed (x : Sources) (t u : ℝ) (h : 1 ≤ lengthAt l a.w t) :
    (P.panel x).Y t u = P.transport x t (lengthAt l a.w t*u) +
      a.w*u * P.J x t (lengthAt l a.w t*u) := by
  have j := (zero_lt_one.trans_le h).ne'
  simp only [Panel.Y,panel,transport,Chart.drift,Chart.tail,cutoff,Join.rate,J,jac,change,
    cutoff_deriv,mul_div_cancel_left₀ _ j,iteratedDeriv_one]
  field_simp
  ring

theorem panel_ends (x : Sources) (t : ℝ) :
    (P.panel x).X t 0 = 0 ∧ (P.panel x).X t 1 = P.armLength x t ∧
    (P.panel x).Y t 0 = 0 ∧ (P.panel x).Y t 1 = P.armSpeed x t := by
  have j : χ 0 = 1 := by simpa [cutoff] using cutoff_one le_rfl (show (0:ℝ) ≤ 11*1/20 by norm_num)
  have k : χ 1 = 0 := by simpa [cutoff] using cutoff_zero le_rfl (show (3:ℝ)*1/4 ≤ 1 by norm_num)
  simp [Panel.X,Panel.Y,panel,j,k,armLength,armSpeed]

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.panel_speed

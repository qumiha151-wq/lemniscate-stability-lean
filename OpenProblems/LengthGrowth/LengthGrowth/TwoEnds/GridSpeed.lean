import LengthGrowth.TwoEnds.MovingGrid

/-! # The affine normalization of both arms and equality of the mixed derivatives -/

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

namespace Grid
variable {ξ ε z : ℝ}

namespace Panel
variable (P : Panel) (F : Frame)

def Z (t u : ℝ) := (F.offset t + P.sign * P.X t u) / F.width t
def Zu (t u : ℝ) := P.sign * P.J t u / F.width t
def Zt (t u : ℝ) := (F.left t + P.sign * P.Y t u - P.Z F t u * F.total t) / F.width t
def Ztu (t u : ℝ) := (P.sign * P.I t u - P.Zu F t u * F.total t) / F.width t

theorem z_space (t u : ℝ) : HasDerivAt (P.Z F t) (P.Zu F t u) u :=
  (((P.space t u).const_mul P.sign).const_add (F.offset t)).div_const (F.width t)

theorem z_mixed (t u : ℝ) : HasDerivAt (P.Zt F t) (P.Ztu F t u) u :=
  ((((P.mixed t u).const_mul P.sign).const_add (F.left t)).sub
    ((P.z_space F t u).mul_const (F.total t))).div_const (F.width t)

theorem Good.time (h : P.Good) (k : F.Good) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun r => P.Z F r u) (P.Zt F t u) t := by
  have e := (k.positive t).ne'
  apply (((k.shift.d t ht).add ((h.travel P ht u).const_mul P.sign)).div
    (k.size.d t ht) e).congr_deriv
  simp only [Zt,Z,Pi.add_apply]
  field_simp

theorem Good.cross (h : P.Good) (k : F.Good) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun r => P.Zu F r u) (P.Ztu F t u) t := by
  have e := (k.positive t).ne'
  apply (((h.expand P ht u).const_mul P.sign).div (k.size.d t ht) e).congr_deriv
  simp only [Ztu,Zu]
  field_simp

def wave (ξ t u : ℝ) := cos (ξ*P.Z F t u)
def pulse (ξ t u : ℝ) := sin (ξ*P.Z F t u)
def weight (ξ t u : ℝ) := P.Zu F t u * P.wave F ξ t u
def transfer (ξ t u : ℝ) := P.Zt F t u * P.wave F ξ t u
def variation (ξ t u : ℝ) :=
  P.Ztu F t u * P.wave F ξ t u - ξ * P.Zt F t u * P.Zu F t u * P.pulse F ξ t u

theorem transfer_space (ξ t u : ℝ) :
    HasDerivAt (P.transfer F ξ t) (P.variation F ξ t u) u := by
  apply ((P.z_mixed F t u).mul ((P.z_space F t u).const_mul ξ).cos).congr_deriv
  rw [variation,wave,pulse]
  ring

theorem Good.weight_time (h : P.Good) (k : F.Good) (ξ : ℝ) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun r => P.weight F ξ r u) (P.variation F ξ t u) t := by
  apply ((h.cross P F k ht u).mul ((h.time P F k ht u).const_mul ξ).cos).congr_deriv
  rw [variation,wave,pulse]
  ring

end Panel
end Grid
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Grid.Panel.transfer_space
#print axioms LengthGrowth.TwoEnds.Motion.Grid.Panel.Good.weight_time

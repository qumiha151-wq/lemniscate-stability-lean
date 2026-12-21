import LengthGrowth.TwoEnds.SignedAccuracy

/-! # Undo the constant-speed chart to measure curvature in signed arclength -/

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


open Gauge
namespace System
variable (D : System a n R l m η C B)


variable {z : ℝ}

def arcIndex (x : Sources) (t s : ℝ) := (s + (D.span x t).2) / (D.data x).width t

def observed (x : Sources) (t s : ℝ) := (D.data x).K t (2*D.arcIndex x t s)
def observedP (x : Sources) (t s : ℝ) := (D.data x).Kjet 1 t (2*D.arcIndex x t s)

theorem width_eq (x : Sources) (t : ℝ) :
    (D.data x).width t = (D.span x t).1 + (D.span x t).2 :=
  (D.frame_span x t).2

theorem Evolution.index_mem (e : D.Evolution x)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    D.arcIndex x t s ∈ Icc (0:ℝ) 1 := by
  have p := (e.fixed_interval D).positive t
  rw [arcIndex]
  exact ⟨div_nonneg (by linarith [hs.1]) p.le,
    (div_le_one p).mpr (by rw [D.width_eq]; exact add_le_add_left hs.2 _)⟩

theorem Evolution.index_eq (e : D.Evolution x) (t s : ℝ) :
    D.point x t (D.arcIndex x t s) = s := by
  rw [point,arcIndex,(D.frame_span x t).1]
  change (D.data x).width t * _ - _ = _
  rw [mul_div_cancel₀ _ ((e.fixed_interval D).positive _).ne',add_sub_cancel_right]

theorem Evolution.observed_deriv (e : D.Evolution x) (ht : 0 < t) (s : ℝ) :
    HasDerivAt (D.observed x t) (D.observedP x t s) s := by
  have d := (e.fixed_interval D).Kjet_d _ ht 0 (2*D.arcIndex x t s)
  rw [Neumann.Data.Kjet_zero] at d
  have j := (((hasDerivAt_id' s).add_const (D.span x t).2).div_const ((D.data x).width t)).const_mul 2
  apply (d.comp s j).congr_deriv
  have p := (e.fixed_interval D).positive t
  unfold observedP Neumann.Data.stride
  field_simp

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.observed_deriv

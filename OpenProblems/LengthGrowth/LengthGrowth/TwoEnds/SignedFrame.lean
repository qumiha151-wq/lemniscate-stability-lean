import LengthGrowth.TwoEnds.CentreLimit

/-! # A moving orthonormal frame on the full signed interval -/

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

open LengthGrowth.Winding
variable {r δ : ℝ}

def atLength (x : Sources) (t s : ℝ) := (D.data x).locus t (D.arcIndex x t s)
def atAngle (x : Sources) (t s : ℝ) := (D.data x).angle t (D.arcIndex x t s)
def atCurve (x : Sources) (t s : ℝ) := (D.data x).V t (D.arcIndex x t s)

theorem index_d (x : Sources) (t s : ℝ) :
    HasDerivAt (D.arcIndex x t) (1/(D.data x).width t) s :=
  ((hasDerivAt_id' s).add_const _).div_const _

theorem Evolution.length_d (e : D.Evolution x) (t s : ℝ) :
    HasDerivAt (D.atLength x t) (Winding.spin (D.atAngle x t s)) s := by
  have j := ((e.fixed_interval D).toRegular.locus_space _ t (D.arcIndex x t s)).scomp s
    (D.index_d x t s)
  rw [Complex.real_smul] at j
  apply j.congr_deriv
  have k : ((D.data x).width t:ℂ) ≠ 0 := by exact_mod_cast ((e.fixed_interval D).positive t).ne'
  rw [atAngle]
  push_cast
  field_simp

theorem Evolution.angle_d (e : D.Evolution x) (t s : ℝ) :
    HasDerivAt (D.atAngle x t) (D.atCurve x t s) s := by
  apply (((e.fixed_interval D).toRegular.dangle _ t (D.arcIndex x t s)).comp s
    (D.index_d x t s)).congr_deriv
  have k := (e.fixed_interval D).positive t
  unfold atCurve
  field_simp

theorem Evolution.curve_close (e : D.Evolution x) (b : Accurate R a.w η C) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    |D.atCurve x t s - a.k s| ≤ exp (-η*t)/100 := by
  have v := (e.accuracy D b ht (e.index_mem D hs)).1
  rw [e.index_eq D] at v
  exact v

theorem Evolution.origin_mem (e : D.Evolution x) (t : ℝ) :
    (0:ℝ) ∈ Icc (-(D.span x t).2) (D.span x t).1 :=
  ⟨neg_nonpos.mpr (e.coupled.positive t).2.le,(e.coupled.positive t).1.le⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.length_d
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.angle_d

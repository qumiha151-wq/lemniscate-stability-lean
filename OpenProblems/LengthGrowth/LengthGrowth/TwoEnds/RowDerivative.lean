import LengthGrowth.TwoEnds.EveryRow

/-! # Spatial derivatives up to the moving endpoints for every time -/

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


variable {f g : H} {Y : Fields} {p : ℝ → LowJet} {i : Fin 2}

theorem OnArm.integral (h : OnArm l d) (hs : s ∈ Icc 0 l) :
    row d 0 s = row d 0 0 + ∫ z in (0:ℝ)..s, row d 1 z := by
  have e : (∫ z in (0:ℝ)..s, row d 1 z) = readPrimitive (d 1) s := by
    rw [readPrimitive,max_eq_left hs.1]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hs.2) le_rfl) (h.1 1)
  rw [e]
  change observe (d 0) (d 1) s = observe (d 0) (d 1) 0 + _
  simp [observe,readPrimitive]

theorem OnArm.deriv (h : OnArm l d) (hs : s ∈ Icc 0 l) :
    HasDerivWithinAt (row d 0) (row d 1 s) (Icc 0 l) s := by
  exact ((read_ftc (row_cont d 1) s).const_add (row d 0 0)).hasDerivWithinAt.congr
    (fun _ j => h.integral j) (h.integral hs)

theorem OnArm.interior (h : OnArm l d) (hs : s ∈ Ioo 0 l) :
    HasDerivAt (row d 0) (row d 1 s) s :=
  (h.deriv (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

theorem row_center (d : LowJet) : row d 0 0 = (tag d).re := observe_eq _ _ le_rfl

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.OnArm.integral
#print axioms LengthGrowth.TwoEnds.Motion.OnArm.deriv
#print axioms LengthGrowth.TwoEnds.Motion.row_center

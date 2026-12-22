import Migration.Carrier.MovingFrame.MatrixPaths

/-! # The Fourier product formula for one row and input component -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

variable (l : a ≤ b) (f : ContinuousData a b) (t : Icc a b) (h : r ≤ q)

def piece (l : a ≤ b) (q r : ℕ) (M : Mat) (f : ContinuousData a b)
    (t : Icc a b) (e j : Bool) (x : ℝ) :=
  (M e j).atTime t x * val l q r f j t x

include h

theorem piece_cont (M : Mat) (e j : Bool) :
    Continuous (piece l q r M f t e j) :=
  ((M e j).cell t).smooth.continuous.mul (val_cont l q r f j t h)

theorem piece_cyc (M : Mat) (e j : Bool) :
    Cyclic (piece l q r M f t e j) :=
  ((M e j).cell t).cyc.mul (val_cycle l q r f j t h)

theorem piece_sum (M : Mat) (e j : Bool) (n : ℤ) :
    HasSum (fun m => block a b r M (e,n) (j,m) t * raw q (j,m) f t)
      (cf 0 (piece l q r M f t e j) n) := by
  have z := ((M e j).cell t).product (val_cont l q r f j t h) 0 n
  apply ((Equiv.subLeft n).hasSum_iff.mpr z).congr_fun
  intro m
  simp only [Function.comp_apply,Equiv.subLeft_apply,sub_sub_cancel,val_cf l q r f j h,
    block,ContinuousMap.smul_apply,Factor.coef_apply,smul_eq_mul]
  ring

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.piece_cont
#print axioms MigrationGeometry.Carrier.MovingFrame.piece_sum

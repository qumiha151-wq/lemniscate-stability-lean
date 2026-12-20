import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! # Cubical differences with coefficients modulo two -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

abbrev Grid (ι : Type) := ι → ℕ
abbrev Bit := ZMod 2
abbrev Field (ι : Type) := Grid ι → Bit
abbrev Form (ι : Type) := List ι → Field ι

def move (x : Grid ι) (i : ι) (n : ℕ) := x+Pi.single i n

theorem self (x : Grid ι) (i : ι) (n : ℕ) : move x i n i=x i+n := by simp [move]

theorem other (x : Grid ι) {i j : ι} (h : j≠i) (n : ℕ) : move x i n j=x j := by
  simp [move,Pi.single_eq_of_ne h]

theorem stay (x : Grid ι) (i : ι) : move x i 0=x := by simp [move]

theorem twice (x : Grid ι) (i : ι) (m n : ℕ) : move (move x i m) i n=move x i (m+n) := by
  funext j
  by_cases h : j=i
  · subst j;rw [self,self,self,add_assoc]
  · rw [other _ h,other _ h,other _ h]

theorem commute (x : Grid ι) (i j : ι) (m n : ℕ) :
    move (move x i m) j n=move (move x j n) i m := by simp only [move,add_right_comm]

def diff (N : ℕ) (i : ι) (f : Field ι) (x : Grid ι) := f (move x i N)+f x

def face (i : ι) (f : Form ι) : Form ι := fun S => f (i::S)

def bd (N : ℕ) (f : Form ι) : Form ι
  | [] => fun _ => 0
  | i::S => fun x => diff N i (f S) x+bd N (face i f) S x

theorem bd_cons (N : ℕ) (f : Form ι) (i : ι) (S : List ι) :
    bd N f (i::S)=diff N i (f S)+bd N (face i f) S := by
  rw [bd]
  rfl

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.bd_cons
#print axioms ClosedSimilarity.Limits.Ray.Cube.commute

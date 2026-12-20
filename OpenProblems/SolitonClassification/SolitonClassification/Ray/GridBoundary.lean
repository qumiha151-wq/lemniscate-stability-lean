import SolitonClassification.Ray.GridSums

/-! # Discrete Stokes identity on a rectangular grid -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

def total (N : ℕ) (f : Form ι) : Form ι := fun S => box N S (f S)

theorem line_bd (N : ℕ) (i : ι) (f : Form ι) (S : List ι) :
    line N i (bd N f S)=bd N (fun T => line N i (f T)) S := by
  induction S generalizing f with
  | nil => funext x;simp [line,bd]
  | cons j S ih =>
    rw [bd_cons,bd_cons,line_add,line_diff,ih]
    rfl

theorem stokes (N : ℕ) (f : Form ι) (S : List ι) :
    box N S (bd 1 f S)=bd N (total N f) S := by
  induction S generalizing f with
  | nil => rfl
  | cons i S ih =>
    rw [bd_cons,bd_cons]
    simp only [box,box_add,box_diff,line_add,ih,telescope,line_bd]
    rfl

theorem box_congr (N : ℕ) (S : List ι) {f g : Field ι} {x : Grid ι}
    (h : ∀ y, (∀ j, j∉S → y j=x j) → f y=g y) : box N S f x=box N S g x := by
  induction S generalizing x with
  | nil => exact h x (fun _ _ => rfl)
  | cons i S ih =>
    apply Finset.sum_congr (s₁ := Finset.range N) rfl
    intro m _
    apply ih
    intro y v
    apply h y
    intro j b
    rw [List.mem_cons,not_or] at b
    rw [v j b.2,other _ b.1]

theorem box_zero (N : ℕ) (S : List ι) (x : Grid ι) : box N S 0 x=0 := by
  induction S generalizing x with
  | nil => rfl
  | cons i S ih => simp only [box,line,ih,Finset.sum_const_zero]

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.stokes
#print axioms ClosedSimilarity.Limits.Ray.Cube.box_congr

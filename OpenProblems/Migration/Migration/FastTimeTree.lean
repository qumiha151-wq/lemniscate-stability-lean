import Migration.FastTimePieces

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Pieces

theorem assoc (p q r : StatsPair) :
    plusPair (plusPair p q) r = plusPair p (plusPair q r) := by
  simp only [plusPair,Stats.add,max_assoc,add_assoc]

theorem zero_plus (p : StatsPair) : plusPair (Fast.val 0) p = p := by
  simp [plusPair,Fast.val,Stats.add,Stats.scalar]

theorem plus_zero (p : StatsPair) : plusPair p (Fast.val 0) = p :=
  (Fast.plus_comm ..).trans (zero_plus p)

def collect (w : ℕ) : List Pieces → StatsPair
  | [] => Fast.val 0
  | x::xs => plusPair (value w x) (collect w xs)

theorem collect_append (w : ℕ) (l r : List Pieces) :
    collect w (l++r) = plusPair (collect w l) (collect w r) := by
  induction l with
  | nil => rw [List.nil_append,collect,zero_plus]
  | cons p t ih => rw [List.cons_append,collect,collect,ih,assoc]

theorem collect_eq {n : ℕ} (w : ℕ) (f : Fin n → Pieces) :
    collect w (List.ofFn f) = Fast.sum (fun i => value w (f i)) := by
  induction n with
  | zero => rw [List.ofFn_zero,collect,Fast.sum]
  | succ n ih => rw [List.ofFn_succ,collect,ih,Fast.sum,Fast.plus_comm]

def tree (w : ℕ) (xs : List Pieces) : Pieces :=
  if xs.length ≤ 1 then xs.headD Pieces.nil
  else let k := xs.length/2
       merge w (tree w (xs.take k)) (tree w (xs.drop k))
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

theorem tree_value (w : ℕ) (xs : List Pieces) :
    value w (tree w xs) = collect w xs := by
  induction xs using tree.induct with
  | case1 xs a =>
    rw [tree,if_pos a]
    match xs with
    | [] => exact nil_value w
    | [x] => exact (plus_zero _).symm
    | _::_::_ => simp at a
  | case2 xs a k l r =>
    dsimp only [k] at l r
    rw [tree,if_neg a]
    simp only [merge_value,l,r,←collect_append,List.take_append_drop]

def sum {n : ℕ} (w : ℕ) (f : Fin n → Pieces) := value w (tree w (List.ofFn f))

theorem sum_eq {n : ℕ} (w : ℕ) (f : Fin n → Pieces) :
    sum w f = Fast.sum (fun i => value w (f i)) := by rw [sum,tree_value,collect_eq]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.collect_append
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.collect_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.tree_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.FastTime.sum_eq

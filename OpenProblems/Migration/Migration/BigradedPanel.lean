import Migration.BigradedEdge

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A common rectangle, also valid after spatial differentiation. -/
structure Room (p : Arc) (n m : ℕ) : Prop where
  odd : p.odd
  time : p.tail.length+1 ≤ m
  lo : extent (half p.l) ≤ n
  hi : extent (half p.r) ≤ n
  rem : ∀ j : Fin p.tail.length, extent (half (p.tail.get j)) ≤ n

theorem diff_extent (k : ℤ) (a : Table) :
    extent (half (SpectralCap.diff k a)) = extent (half a) := by
  induction a generalizing k with
  | entry => rfl
  | join j a b l r => simp only [SpectralCap.diff,half,extent,l,r]

theorem jet_extent (a : Table) (j : ℕ) : extent (half (jet a j)) = extent (half a) := by
  induction j with
  | zero => rfl
  | succ j h => rw [jet,diff_extent,h]

def table (n j : ℕ) (b : Table) := realCode n 1 (jet b j)

theorem table_code {b : Table} {n : ℕ} (o : oddOffsets b = true)
    (h : extent (half b) ≤ n) (W j : ℕ) (t x : ℝ) :
    Codes W t x (2*n+1) 0 (2*n+1) (table n j b) (realPart (jet b j) x:ℂ) := by
  have p : extent (half (jet b j)) ≤ n := by rw [jet_extent];exact h
  simpa only [table,realRow,SpectralCap.realPart,Nat.cast_one] using
    spatial ((jet_odd _ _).trans o) p 1 W t x

def rawCode (W n m j : ℕ) (p : Arc) :=
  pairAdd (pairAdd (endpoint W m (-1) (table n j p.l))
    (endpoint W m 1 (table n j p.r)))
    (gather (fun i : Fin p.tail.length => onTail W m i.val (table n j (p.tail.get i))))

def rawRate (p : Arc) (j : ℕ) (s x : ℝ) :=
  realPart (jet p.l j) x - realPart (jet p.r j) x +
    ∑ i : Fin p.tail.length, rate i.val s * realPart (jet (p.tail.get i) j) x

def rateCode (W n m j : ℕ) (p : Arc) :=
  pairAdd (pairScale 4 (place W m
    (pairAdd (table n j p.l) (pairNeg (table n j p.r)))))
    (gather (fun i : Fin p.tail.length => onSlope W m i.val (table n j (p.tail.get i))))

variable {p : Arc} {n m : ℕ} (r : Room p n m) {s t : ℝ}

theorem time_deriv (p : Arc) (j : ℕ) (s x : ℝ) :
    HasDerivAt (fun u => p.row j u x) (rawRate p j s x) s := by
  have f (i : Fin p.tail.length) := (tail_deriv i.val s).mul_const (realPart (jet (p.tail.get i) j) x)
  have g := ((hasDerivAt_id' s).mul_const (realPart (jet p.l j) x)).add
    (((hasDerivAt_id' s).const_sub 1).mul_const (realPart (jet p.r j) x))
  simp only [one_mul,neg_mul,←sub_eq_add_neg] at g
  exact g.add (HasDerivAt.fun_sum fun i _ => f i)

include r in
theorem Room.slot (i : Fin p.tail.length) : i.val+2 ≤ m := by
  have v := r.time
  omega

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.table_code
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.time_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Room.slot

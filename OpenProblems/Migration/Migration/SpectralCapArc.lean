import Migration.SpectralCapFactor

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A Chebyshev piece with the two endpoints stored separately.
The entries in tail correspond to positive time harmonics 2,3,...
after subtracting their affine endpoint interpolants. -/
structure Arc where
  l : Table
  r : Table
  tail : List Table

def unit : ℕ := 2^257

theorem unit_pos : 0 < (unit:ℝ) := by unfold unit;positivity

namespace Arc
variable (p : Arc)

def weight (s : ℝ) (j : Fin p.tail.length) := 2*pathWeight j.val (1-2*s)

def row (n : ℕ) (s x : ℝ) :=
    s*realPart (jet p.l n) x + (1-s)*realPart (jet p.r n) x +
    ∑ j : Fin p.tail.length, p.weight s j * realPart (jet (p.tail.get j) n) x

def pure (s x : ℝ) := p.row 0 s x / unit

def odd : Prop := oddOffsets p.l = true ∧ oddOffsets p.r = true ∧
  ∀ j : Fin p.tail.length, oddOffsets (p.tail.get j) = true

theorem row_left (n : ℕ) (x : ℝ) : p.row n 1 x = realPart (jet p.l n) x := by
  simp [row,weight,show (1:ℝ)-2 = -1 by norm_num,pathWeight_end]

theorem row_right (n : ℕ) (x : ℝ) : p.row n 0 x = realPart (jet p.r n) x := by
  simp [row,weight,pathWeight_start]

theorem reflected (o : p.odd) (n : ℕ) (s x : ℝ) : p.row n s (x+Real.pi) = -p.row n s x := by
  have t (a : Table) (h : oddOffsets a = true) :=
    sign_change (t:=jet a n) ((jet_odd a n).trans h) x
  have e (j : Fin p.tail.length) := t _ (o.2.2 j)
  simp only [row,t _ o.1,t _ o.2.1,e,mul_neg,Finset.sum_neg_distrib,neg_add]

theorem drow (n : ℕ) (s x : ℝ) : HasDerivAt (p.row n s) (p.row (n+1) s x) x := by
  have d (t : Table) := derivative (jet t n) x
  have f (j : Fin p.tail.length) := (d (p.tail.get j)).const_mul (p.weight s j)
  have y := ((d p.l).const_mul s).add ((d p.r).const_mul (1-s))
  exact y.add (HasDerivAt.fun_sum (fun j _ => f j))

theorem row_eq (n : ℕ) (s : ℝ) :
    iteratedDeriv n (p.pure s) = fun x => p.row n s x / unit := by
  induction n with
  | zero => rw [iteratedDeriv_zero];rfl
  | succ n h =>
    rw [iteratedDeriv_succ,h]
    exact funext fun x => ((p.drow n s x).div_const _).deriv

end Arc

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.row_left
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.row_right
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.reflected
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.row_eq

import Migration.TimeCalcFinal
import Migration.FastRateFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def info (a : Factor) (t : Table) :=
  let w := a.w+1
  let rev := fun n g => Compact.Aligned.read w (Compact.reverse w n g)
  let left := shiftPair w a.n (Fast.val a.c)
  let middle := plusPair (shiftPair w (a.n+1) (directPair w t)) (rev (a.n-1) t)
  let right := Band.joint (directPair w a.g) (rev a.n a.g)
  plusPair (plusPair left middle) (minusPair (scalePair (2^a.shift) right))

theorem info_eq (a : Factor) (t : Table) : info a t = a.info t := by
  simp only [info,Factor.info,Factor.err,realExpr,sqExpr,Fast.add,Fast.neg,Fast.scale,
    Fast.mul,Fast.shift,Fast.direct,Fast.mirror_eq,Compact.reverse_eq,Fast.scalar,Band.joint_eq]

def inspect (a : Factor) (t : Table) :=
  let z := info a t
  (decide (extent t+1 ≤ a.n) && decide (extent a.g ≤ a.n) && Lane.ok a.w z,
    a.c+(Compact.charge a.w z.1 + Compact.charge a.w z.2))

theorem inspect_eq (a : Factor) (t : Table) : inspect a t = (a.accepts t,a.cost t) := by
  simp only [inspect,info_eq,Compact.charge_eq,Factor.accepts,Factor.cost,Lane.total]

def test (p : Arc) (l r : Factor) (n : ℕ) (δ k : ℚ) :=
  let a := inspect l (jet p.l n)
  let b := inspect r (jet p.r n)
  let bound := max a.2 b.2 + p.costTail n
  a.1 && b.1 && decide ((bound:ℚ)/unit + δ ≤ k)

theorem sound {p : Arc} {l r : Factor} {n : ℕ} {δ k : ℚ} {c s : ℝ}
    (tn : 0 < n) (h : test p l r n δ k = true) (o : p.odd)
    (hc : |c| ≤ (δ:ℝ)) (hs : s ∈ Icc 0 1) (x : ℝ) :
    |iteratedDeriv n (p.angle c s) x| ≤ (k:ℝ) := by
  simp only [test,inspect_eq] at h
  have e : p.accepts l r n = true ∧ (p.budget l r n:ℚ)/unit + δ ≤ k :=
    (Bool.and_eq_true_iff.mp h).imp_right of_decide_eq_true
  apply p.uniform tn o e.1 hs _ x
  refine (add_le_add le_rfl hc).trans ?_
  simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr e.2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.info_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.inspect_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Ceiling.sound

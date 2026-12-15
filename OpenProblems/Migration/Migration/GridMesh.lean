import Migration.GridList

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def width (i : ℕ) : ℝ := (slot i).1 / 2^50
def K (i : ℕ) : ℝ := (slot i).2 / 64
def cost (i : ℕ) : ℝ := (fee (slot i) : ℝ) / scale

variable {i : ℕ}

theorem width_pos (hi : i ≤ 453) : 0 < width i :=
  div_pos (Nat.cast_pos.mpr (safe hi).1) (by norm_num)

theorem roots (hi : i ≤ 453) : 4 ≤ K i ∧ K i ≤ 263 := by
  obtain ⟨_,a,b,_⟩ := safe hi
  have l : (256:ℝ) ≤ (slot i).2 := by exact_mod_cast a
  have r : ((slot i).2:ℝ) ≤ 16832 := by exact_mod_cast b
  unfold K
  constructor <;> linarith only [l,r]

theorem ratio (hi : i < 453) : 9/10*K i ≤ K (i+1) ∧ 9/10*K (i+1) ≤ K i := by
  have u : 9*((slot i).2:ℝ) ≤ 10*(slot (i+1)).2 := by exact_mod_cast (neighboring hi).1
  have v : 9*((slot (i+1)).2:ℝ) ≤ 10*(slot i).2 := by exact_mod_cast (neighboring hi).2
  unfold K
  constructor <;> linarith only [u,v]

theorem fee_eq (j : ℕ) : cost j = 1005/1000*width j*(K j)^4 := by
  unfold cost scale fee width K
  push_cast
  ring

theorem bounds (hi : i ≤ 453) : 1/100 ≤ cost i ∧ cost i ≤ 1/4 := by
  obtain ⟨_,_,_,l,r⟩ := safe hi
  have p : (0:ℝ) < scale := by norm_num [scale]
  have a : (scale:ℝ) ≤ 100*fee (slot i) := by exact_mod_cast l
  have b : 4*(fee (slot i):ℝ) ≤ scale := by exact_mod_cast r
  rw [cost,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith only [a,b]

theorem mesh (hi : i ≤ 453) :
    1/160 ≤ width i * K i ^ 4 ∧ 1005/1000 * width i * K i ^ 4 ≤ 1/4 := by
  have h := bounds hi
  rw [fee_eq] at h
  constructor <;> linarith only [h.1,h.2]

theorem span_eq : ∑ i ∈ Finset.range 454, width i = 1/1024 := by
  have u : ∑ i ∈ Finset.range 454, (slot i).1 = 2^40 := by
    simpa only [slot,count,time_sum] using totals Prod.fst rows
  unfold width
  rw [←Finset.sum_div,←Nat.cast_sum,u]
  norm_num

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.width_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.roots
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.ratio
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.fee_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.mesh
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.span_eq

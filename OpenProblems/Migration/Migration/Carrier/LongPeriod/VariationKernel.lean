import Migration.Carrier.LongPeriod.RowDifference

/-! # A fixed summable kernel with every moment for the change of phase -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {z w ξ τ : ℝ}

theorem atom_rapid : Rapid atom := by
  constructor
  · intro t
    unfold atom
    split <;> norm_num
  intro k
  exact ((hasSum_ite_eq (0:ℤ) (1:ℝ)).congr_fun (g := fun t => wt t ^ k * atom t)
    (by intro t; by_cases p : t = 0 <;> simp [p,atom,wt])).summable

theorem variation_rapid : Rapid variation := by
  constructor
  · intro t
    have := atom_rapid.nn t
    unfold variation
    positivity
  intro k
  have d := jacV_smooth.fast.summable k
  apply (((atom_rapid.summable k).mul_left 4).add (d.mul_left 2)).congr
  intro t
  simp only [variation]
  ring

def shiftKernel (t : ℤ) := wt t ^ 3 * variation t

theorem shift_major (j : ℕ) : Majorant j shiftKernel := by
  refine ⟨fun t => mul_nonneg (pow_pos (wt_pos t) _).le (variation_rapid.nn _),?_⟩
  simpa only [shiftKernel,pow_add,mul_assoc] using variation_rapid.summable (j+3)

def changeCost (τ : ℝ) := |τ| * (1+|τ|)^3

theorem change_nn (τ : ℝ) : 0 ≤ changeCost τ := by unfold changeCost; positivity

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.variation_rapid
#print axioms MigrationGeometry.Carrier.LongPeriod.shift_major

import Migration.CubicPaid
import Migration.CubicBend

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive

open Twin
variable {a : Archive} {b : ℕ → Account} {q w : ℕ → ℝ} {small : a.Small}
  {i : ℕ} {s : ℝ}

/-- Further tests on the already specified numerical rows. -/
def MeshLimits : Prop :=
  ∀ i ≤ 453, referenceRoot i ≤ 263 ∧ IncrementBound (row i).E (LabelRate.h (453-i))

variable (t : a.CheckedPath small b q w)
namespace CheckedPath
include t

theorem bend (inc : MeshLimits) (hi : i ≤ 453) : (a.P small i).Bending := by
  intro s hs
  have h : s ∈ Icc 0 (a.pieces small i).S := Ioc_subset_Icc_self hs
  obtain ⟨kp,c⟩ := inc i hi
  rw [← a.widths small i hi] at c
  exact bending_from_stress (t.model _ hi _ h) (root_positive i hi) kp
    ((t.scalar i hi).rate_floor c h) (t.scalar.lower hi h)
    ((t.close hi h).trans (t.sheet.light hi))

theorem plan (inc : MeshLimits) : Panel.Plan (a.P small) referenceRoot := by
  refine ⟨AngularPiece.zero _ _,fun i _ => clocks _ _ i,a.aligned small,?_,
    fun _ hi _ hs => t.scalar.lower hi hs,
    fun _ hi _ hs => (t.close hi hs).trans (t.sheet.light hi)⟩
  · intro j hj
    refine (a.P small j).paid_allowance (t.bend inc hj)
      (by omega) ?_ (t.scalar.source hj (t.sources j hj))
    apply le_trans _ (LabelRate.prefix (j:=j) (by omega))
    unfold Panel.charge
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have le := Finset.mem_range.mp hi
    have width : (a.P small i).S = LabelRate.h (453-i) :=
      a.widths small i (by omega)
    unfold Panel.bill referenceRoot
    rw [width]

theorem peaks (short : ∀ j ≤ 453, (a.tail j).length ≤ 15) : Peaks (a.P small) := by
  intro j hj s hs
  have pos := (a.P small j).size
  have load : 0 ≤ Panel.load (453-j) := by unfold Panel.load; positivity
  rw [← Real.sqrt_sq pos.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ period_pos,mul_comm _ period]
  exact t.peak j hj (short j hj) s hs

end CheckedPath
end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.bend
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.plan
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.peaks

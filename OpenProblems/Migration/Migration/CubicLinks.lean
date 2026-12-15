import Migration.CubicBudget
import Migration.CubicRecursion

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
variable {a : Archive} {b : ℕ → Account} {small : a.Small} {u : ℕ → ℝ → ℝ → ℝ}
  {i : ℕ} {s : ℝ}

theorem Funding.angular (f : a.Funding b) (small : a.Small) (j : ℕ) (hj : j ≤ 453) :
    (a.pieces small j).Inputs (b j) ∧ Fits (b j) (a.pieces small j).S j := by
  obtain ⟨e,t⟩ := f.rows j hj
  rw [← a.widths small j hj] at e t
  refine ⟨e.inputs ?_,t⟩
  intro s x
  rw [a.angles small j hj,a.widths small j hj]
  exact a.encoded_eq hj s x

theorem Funding.center (f : a.Funding b) (c : a.Checks)
    (hi : i ≤ 453) (hs : s ∈ Icc 0 (a.P small i).S) :
    ‖centreDir (a.P small i).f s‖ ≤ (b i).G := by
  have h := c.all small
  have init : ‖centreDir (a.pieces small 453).f (a.pieces small 453).S‖ ≤ 31/10^34 := by
    rw [centreDir_initial (a.raw small),norm_neg]
    exact discarded_le_1296e36.trans (by norm_num)
  have m := f.linked.means h (a.seams small) init (f.angular small) i hi
  obtain ⟨z,t⟩ := f.angular small i hi
  exact (z.transfer t _ m (fun _ hu => h.upper hi hu)
    (fun _ hu => h.localLower hi hu) s hs).2

theorem Funding.cubic (f : a.Funding b) (c : a.Checks) (hi : i ≤ 453)
    (test : ∀ s ∈ Icc 0 (a.P small i).S, Panel.Template (referenceRoot i) ((a.P small i).f s)) :
    (a.P small i).integralMass ≤
      period * cubicPayment (b i) (LabelRate.h (453-i)) (referenceRoot i) i := by
  obtain ⟨z,t⟩ := f.angular small i hi
  rw [← a.widths small i hi]
  exact (c.all small).sharp_source hi (cubic_source _ _ z.rms t.pos t.ng t.small (fun _ hs => f.center c hi hs)
    (root_positive i hi) test)

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.angular
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.center
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.cubic

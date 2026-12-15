import Migration.CubicChord
import Migration.CubicPeak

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

structure CheckedPath (a : Archive) (small : a.Small) (b : ℕ → Account) (q w : ℕ → ℝ) :
    Prop where
  scalar : AllPass (a.pieces small)
  sheet : Sheet b q w
  angle : a.MomentsOK b
  model : ∀ i ≤ 453, ∀ s ∈ Icc 0 (a.pieces small i).S,
    Panel.Template (referenceRoot i) ((a.pieces small i).f s)

variable (t : a.CheckedPath small b q w)

namespace CheckedPath
include t

theorem close (hi : i ≤ 453) (hs : s ∈ Icc 0 (a.pieces small i).S) :
    ‖centreDir (a.pieces small i).f s‖ ≤ (b i).G :=
  t.sheet.chord t.angle t.scalar hi hs

theorem local_bound (hi : i ≤ 453) :
    let p := a.pieces small i
    p.S * ((row i).E.cap ^ 3 * ∫ x in (0:ℝ)..p.S, p.localMass x) ≤
      period * cubicPayment (b i) p.S (referenceRoot i) i :=
  cubic_source _ _ (t.angle.integral small hi) (t.sheet.pos i hi) (t.sheet.tiny i hi).1
    (t.sheet.light hi) (fun _ hs => t.close hi hs) (root_positive i hi) (t.model i hi)

theorem sources (j : ℕ) (hj : j ≤ 453) : (a.pieces small j).Source j := by
  have y := t.sheet.ceiling hj
  rw [← a.widths small _ hj] at y
  exact (t.local_bound hj).trans ((mul_le_mul_of_nonneg_left y period_pos.le).trans_eq (by ring))

theorem affordable : Panel.Affordable (a.P small) referenceRoot := by
  apply (t.sheet.accumulate a small).pays (a.mesh_cost small)
  intro j hj
  have y := t.sheet.fee j hj
  rw [← a.widths small _ hj] at y
  rw [Panel.magnitude,Real.sqrt_le_iff,div_le_iff₀ period_pos,mul_comm _ period]
  exact ⟨(t.sheet.limit _ hj).1,(t.scalar.sharp_source hj (t.local_bound hj)).trans
    (mul_le_mul_of_nonneg_left y period_pos.le)⟩

theorem peak (j : ℕ) (hj : j ≤ 453) (short : (a.tail j).length ≤ 15)
    (s : ℝ) (hs : s ∈ Icc 0 (a.P small j).S) :
    (a.P small j).S^2 * (a.P small j).loadMass s ≤
      period * (195 * (5/4) * Panel.load (453-j))^2 := by
  have mom := t.angle j hj
  have deg := a.load_degree j short
  have y := t.sheet.ceiling hj
  rw [← a.widths small _ hj] at mom deg y
  have pk := defect_peak (t.sheet.pos _ hj) deg mom (a.encoded_panel small hj) s hs
  have idn : (a.P small j).loadMass s =
      (a.pieces small j).radius (right (a.pieces small) 453 j) s ^ 3 *
        (a.pieces small j).localMass s :=
    (a.pieces small j).mass_identity _ _ (offset_pos (a.pieces small) 453 j) s
  rw [idn]
  exact cubic_peak (a.pieces small j) (b j) _ s (t.scalar.upper hj hs)
    (t.close hj hs) pk (root_positive j hj) (t.model j hj s hs)
    (t.sheet.tiny j hj).1 (t.sheet.light hj) y

end CheckedPath
end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.close
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.local_bound
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.sources
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.affordable
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.CheckedPath.peak

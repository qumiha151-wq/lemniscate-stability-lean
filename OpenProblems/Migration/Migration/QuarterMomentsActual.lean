import Migration.QuarterMomentTable
import Migration.QuarterSquareWitness
import Migration.QuarterLipschitzMoments

/-! One finite moment table suffices for all four path balls. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel PrimitiveBounds Laurent PhysicalModes OneSided Quarter ExactInitial
set_option maxHeartbeats 1100000

private theorem evaluated {h : ℝ} (u : PathPhase h) {p : Series} {A : ℝ}
    (cap : mass p ≤ A) : ‖path u p‖ ≤ A := (path_mass u p).trans cap

private theorem evaluated_energy {h : ℝ} (u : PathPhase h) {p : Series}
    (st : Static p) {A : ℝ} (cap : squareMass p ≤ A) : Energy (path u p) A :=
  le_trans (path_energy u st) cap

theorem moments_of_table (tab : MomentTable) (i : ℕ) : Moments (archivePath i) := by
  let u := quarterPhase i
  have v := evaluated u tab.slope
  have vmax := path_flat u (peak_all tab.slopePeak (by norm_num))
  have p := evaluated u tab.short
  have pmax := path_flat u (peak_all tab.shortPeak (by norm_num))
  have gap := evaluated u tab.slopeGap
  rw [path_sub] at gap
  have q := evaluated u tab.square
  have qe := evaluated_energy u (clipped_static slopeSeries) tab.squareEnergy
  change Energy (path u shortSquare) _ at qe
  rw [shortSquare,path_prod] at q qe
  obtain ⟨c,ce⟩ := static_square v vmax p pmax gap q qe
  have w := evaluated u tab.second
  have w0 := evaluated_energy u (staticPart_static secondSeries) tab.fixedEnergy
  have tail := evaluated u tab.secondTail
  rw [path_sub] at tail
  have we := static_second w0 tail
  constructor
  · rw [slope_path]; exact v
  · rw [second_path]; exact w
  · rw [sqSlope,slope_path]; exact c
  · rw [second_path]; exact we
  · rw [sqSlope,slope_path]; exact ce
  · rw [second_path]
    exact ⟨path u (dx secondSeries), path u fourthSeries,
      path_dx u secondSeries,path_dx u (dx secondSeries),
      evaluated u tab.third,evaluated u tab.fourth,
      path_flat u (peak_all tab.fourthPeak (by norm_num))⟩

theorem changeTest_of_table (tab : MomentTable) (i : ℕ) :
    changeTest i := changeTest_of_moments i (moments_of_table tab i)

theorem solution_of_finite_comparisons {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (grid : gridComparison) (tab : MomentTable) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (u : Set.Icc (0:ℝ) (4*duration)),
        u.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z u-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_grid_moments D ab per start grid (fun i _ => moments_of_table tab i)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.changeTest_of_table
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_finite_comparisons

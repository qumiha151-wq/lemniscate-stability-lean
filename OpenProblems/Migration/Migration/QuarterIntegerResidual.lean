import Migration.QuarterLaurentSlope
import Migration.QuarterLaurentSupport

/-! Reduction of the first four physical tests to one finite coefficient
inequality. The large integer comparison is an explicit premise. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PhysicalModes Quarter
set_option maxHeartbeats 800000

/-- The primitive has denominator 2 D^4 before spatial division, D=2^58.
Round the two coordinates separately, including for negative frequencies. -/
def primitiveGrid : ℝ := 2^233

def gridPrimitive : Series := rounded primitiveGrid (primitive stressSeries)

def gridResidual : Series := forcingSeries gridPrimitive

def gridTail : Series := convolve slopeSeries (primitive stressSeries - gridPrimitive)

theorem gridTail_bound :
    mass gridTail ≤ 1541279814979443830282538288 / (2^233*2^58) := by
  have b : 0<primitiveGrid := by unfold primitiveGrid; positivity
  have sz : ((primitive stressSeries).support.card:ℝ) ≤ 81 * 29577 := by
    exact_mod_cast primitive_size
  apply (mass_convolve ..).trans
  apply (mul_le_mul slope_series_bound (mass_roundoff b (primitive stressSeries))
    (mass_nonneg _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sz (by positivity :
    0 ≤ 2/primitiveGrid)) (by positivity)).trans
  norm_num [primitiveGrid]

theorem grid_identity (u x : ℝ) :
    value (gridResidual+gridTail) u x = value residualSeries u x := by
  simp only [gridResidual,gridTail,residualSeries,forcingSeries,value_add,value_sub,value_convolve]
  ring

/-- Sufficient scalar arithmetic comparison. The constant is twice the
sum of majorants in units of 2^(-291), before charging the floor error. -/
def gridComparison : Prop :=
  majorant gridResidual ≤
    326102737814858740418446484382044381404310191150692745629267805156111803632336861652570710
      / (2^233*2^59)

theorem grid_mass (test : gridComparison) :
    mass (gridResidual+gridTail) ≤ 40982242 / 1000000 := by
  apply (mass_add ..).trans
  apply (add_le_add ((mass_le_majorant _).trans test) gridTail_bound).trans
  norm_num

/-- A common envelope works for every time in every window, including
the shared endpoints. This is a sum of separate modal peak bounds. -/
theorem grid_peaks (test : gridComparison) :
    ∃ b : ℤ → ℝ, Summable b ∧ (∑' n, b n) ≤ 40982242 / 1000000 ∧
      ∀ i : ℕ, i<4 → ∀ n : ℤ, ∀ t ∈ Icc 0 duration,
        ‖coeff (physicalResidual ((i:ℝ)*duration+t)) n‖ ≤ b n := by
  let p := gridResidual+gridTail
  refine ⟨peak p,(peak_hasSum p).summable,
    (peak_hasSum p).tsum_eq.le.trans (grid_mass test),?_⟩
  intro i hi n t ht
  rw [←value_residualSeries i hi t ht,←show value p (timePhase ((i:ℝ)*duration+t)) =
    value residualSeries (timePhase ((i:ℝ)*duration+t)) from funext (grid_identity _)]
  exact coeff_le_peak _ _ _

theorem residualTest_of_grid (test : gridComparison) (i : ℕ) (hi : i<4) :
    residualTest i := by
  obtain ⟨b,sb,cap,bound⟩ := grid_peaks test
  exact ⟨b,sb,cap.trans (by norm_num),bound i hi⟩

theorem steps_of_grid (test : gridComparison) (ch : ∀ i : ℕ, i<4 → changeTest i) :
    ∀ i : ℕ, i<4 → StepBounds duration_pos Kbound (archivePath i) radius defectBudget lipBudget :=
  fun i hi => step_of_physical i hi (residualTest_of_grid test i hi) (ch i hi)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.gridTail_bound
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.grid_peaks
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.steps_of_grid

import Migration.ClockworkPeakCost
import Migration.ClockworkDegree

/-! The peak needed in the short terminal window follows from the same
funding certificate as the integrated source. No extra peak data are needed. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngleRecovery.Parametric AngularPiece
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {a : Archive} {b : ℕ → Account}

theorem Funding.peak (f : a.Funding b) (c : a.Checks) (small : a.Small)
    (j : ℕ) (hj : j ≤ 453) (short : (a.tail j).length ≤ 15)
    (s : ℝ) (hs : s ∈ Icc 0 (a.P small j).S) :
    (a.P small j).S^2 * (a.P small j).loadMass s ≤
      period * (195 * (5/4) * Panel.load (453-j))^2 :=
  f.peak_degree c small j hj (a.load_degree j short) s hs

/-- The width times the normalized square root of the physical load. -/
theorem Funding.peak_root (f : a.Funding b) (c : a.Checks) (small : a.Small)
    (j : ℕ) (hj : j ≤ 453) (short : (a.tail j).length ≤ 15)
    (s : ℝ) (hs : s ∈ Icc 0 (a.P small j).S) :
    (a.P small j).S * Real.sqrt ((a.P small j).loadMass s / period) ≤
      195 * (5/4) * Panel.load (453-j) := by
  have pos := (a.P small j).size
  have load : 0 ≤ Panel.load (453-j) := by unfold Panel.load; positivity
  rw [← Real.sqrt_sq pos.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ period_pos,mul_comm _ period]
  exact f.peak c small j hj short s hs

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.peak
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.peak_root

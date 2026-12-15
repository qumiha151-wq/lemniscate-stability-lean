import Migration.GaugeGuard

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {i j : ℕ} {s a : ℝ}

/-- Whenever the launch skips at least one cell, the entire next cell
fits between the two observations. This covers shared endpoints. -/
theorem Plan.skip (p : Plan P k) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S) (gap : i+2 ≤ j) :
    3000*(P (i+1)).S ≤ (P j).t a - (P i).t s := by
  have b := p.ordered (i:=i) le_rfl (by omega) hs
  rw [(p.joins i (by omega)).time] at b
  have c := p.age_le (show i+1 ≤ j by omega) hj (P (i+1)).final_mem ha
    (fun _ => by omega)
  exact (p.clock_lower (j:=i+1) (by omega)).trans (sub_le_sub c b)

theorem Plan.window (p : Plan P k) (hi : i ≤ 453) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S)
    (order : (P i).t s ≤ (P j).t a)
    (short : (P j).t a-(P i).t s ≤ 16^4 * span (k i))
    (block : i < 453 → 250 ≤ k i ∨ 16^4 * span (k i) < 3000*(P (i+1)).S) :
    (i ≤ j+1 ∧ j ≤ i+1) ∨ 250 ≤ k i := by
  have first : i ≤ j+1 := by
    by_contra bad
    have u := p.skip hi ha hs (by omega)
    linarith only [u,order,(P (j+1)).size]
  by_cases h : j ≤ i+1
  · exact Or.inl ⟨first,h⟩
  rcases block (by omega) with b|b
  · exact Or.inr b
  exact ((not_lt.mpr ((p.skip hj hs ha (by omega)).trans short)) b).elim

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.skip
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.window

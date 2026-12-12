import Migration.QuadraticError

/-! The first tracking result with a quadratic arithmetic certificate. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PhysicalModes OneSided Quarter ExactInitial

theorem residualTest_of_quadratic {u q m r : Series} (h : QuadraticTest u q m r)
    (i : ℕ) (hi : i<4) : residualTest i := by
  refine ⟨peak residualSeries,(peak_hasSum _).summable,
    (peak_hasSum _).tsum_eq.le.trans (h.residual_mass.trans (by norm_num)),?_⟩
  intro n t ht
  rw [←value_residualSeries i hi t ht]
  exact coeff_le_peak _ _ _

theorem solution_of_quadratic {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    {u q m r : Series} (h : QuadraticTest u q m r) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (s : Set.Icc (0:ℝ) (4*duration)),
        s.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z s-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_physical_tests D ab per start (residualTest_of_quadratic h) (fun i _ => archive_change i)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.residualTest_of_quadratic
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_quadratic

import Migration.GaugeMesh

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive.Book
open LabelRate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem cross {x t k S : ℝ} (px : 0 < x) (ps : 0 < S)
    (e : 16^4*S*k^4 < 3000*t*(9*x)^4) :
    16^4*HeatBudget.span (x/k) < 3000*(t/S) := by
  unfold HeatBudget.span
  field_simp
  linarith only [e]

theorem bounds {i : ℕ} (hi : i < 453) :
    4*referenceRoot i ≤ 5*referenceRoot (i+1) ∧
    4*referenceRoot (i+1) ≤ 5*referenceRoot i ∧
    (250 ≤ referenceRoot i ∨ 16^4*HeatBudget.span (referenceRoot i) <
      3000*LabelRate.h (453-(i+1))) := by
  have h := checked_link hi
  unfold linkTest at h
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  have rp := root_positive i hi.le
  rw [root_eq] at rp
  rw [lt_div_iff₀ k_pos,zero_mul] at rp
  have px := rp
  have pk := k_pos
  rw [root_eq,root_eq,step_duration]
  refine ⟨?_,?_,?_⟩
  · rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right pk]
    exact_mod_cast a
  · rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right pk]
    exact_mod_cast b
  · rcases c with c|c
    · exact Or.inl ((le_div_iff₀ pk).mpr (by exact_mod_cast c))
    · exact Or.inr (cross px time_pos (by exact_mod_cast c))
end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.bounds

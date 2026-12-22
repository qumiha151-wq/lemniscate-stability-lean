import Migration.Carrier.Macro.FreeTests

/-! # Exact free-end right inverse on continuous coefficient paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ} {D : Law a b d}
  {L K P : ContinuousData a b →L[ℂ] ContinuousData a b}
  {l : a ≤ b}

theorem no_obstruction (v : a < b) (h : SpatialMap D (supTimes a b) L)
    (p : Weighted 2 0 P (scaled (supScale a b) (D.trial v.le)))
    (k : Assembles K (scaled (supScale a b) (D.remainder v.le))) :
    Separates (SolvesC L) := by
  intro W r
  apply forms_ext
  have e := free_tests h W r v.le
  have y := forms_decay k (D.remainder_gain v.le (supTimes a b)) W
    (fun x => r _ _ (continuous_trial h p k x))
  exact D.erase v e y

theorem continuous_inverse (v : a < b) (h : SpatialMap D (supTimes a b) L) :
    ∃ Q : ContinuousData a b →L[ℂ] ContinuousData a b,
      ∀ f, SolvesC L (Q f) f := by
  obtain ⟨K,k,s⟩ := D.complete_remainder v.le
  obtain ⟨P,p⟩ := (D.trial_gain v.le (supScale a b)).weighted
  exact graph_inverse (continuous_linear L) (no_obstruction v h p k) s P (continuous_trial h p k)

theorem Law.free_continuous (D : Law a b d) (v : a < b) :
    ∃ L Q : ContinuousData a b →L[ℂ] ContinuousData a b,
      SpatialMap D (supTimes a b) L ∧ ∀ f, SolvesC L (Q f) f := by
  obtain ⟨L,h⟩ := spatial_exists D (supTimes a b)
  obtain ⟨Q,t⟩ := continuous_inverse v h
  exact ⟨L,Q,h,t⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.free_continuous

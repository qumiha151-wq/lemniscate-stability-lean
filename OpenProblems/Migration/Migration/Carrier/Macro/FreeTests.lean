import Migration.Carrier.Macro.ContinuousTrial

/-! # Use a single period mode with any primitive or constant time path -/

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

theorem single_solves (L : ContinuousData a b →L[ℂ] ContinuousData a b) (j : Slot)
    {f g : Paths a b} (r : Evolves f (incl a b g)) :
    SolvesC L (encoded 2 j f) (put j g - L (encoded 2 j f)) := by
  intro i
  rw [sub_add_cancel,raw_encoded,get_put]
  split
  · exact r
  intro s t
  simp

theorem single_test (h : SpatialMap D (supTimes a b) L)
    (W : ContinuousData a b →L[ℂ] ℂ) (v : ∀ u f, SolvesC L u f → W f = 0)
    (j : Slot) {f g : Paths a b} (r : Evolves f (incl a b g)) :
    HasSum (fun i => forms W i (f * D.matrix i j)) (forms W j g) := by
  have y := v _ _ (single_solves L j r)
  rw [map_sub,sub_eq_zero] at y
  change HasSum _ (W (put j g))
  rw [y]
  apply (map_columns W _).congr_fun
  intro i
  rw [h i j f,mul_comm]
  rfl

theorem free_tests (h : SpatialMap D (supTimes a b) L)
    (W : ContinuousData a b →L[ℂ] ℂ) (v : ∀ u f, SolvesC L u f → W f = 0)
    (l : a ≤ b) : Erases l D.matrix (forms W) where
  const j := by
    have r : Evolves (1 : Paths a b) (incl a b 0) := by
      intro s t
      simp
    simpa only [one_mul,map_zero] using single_test h W v j r
  integral j f := single_test h W v j (startTest_evolves l f)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.free_tests

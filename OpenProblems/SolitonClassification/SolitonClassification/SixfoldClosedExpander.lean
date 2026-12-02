import SolitonClassification.SixfoldActualColumnEntries
import SolitonClassification.SixfoldCenterTrajectory
import SolitonClassification.SixfoldBroadTrajectory
import SolitonClassification.SixfoldActualColumns

/-! Existence of the actual sixfold homothetic expander from both integer state traces and its two moving-endpoint variations. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open SolitonClassification.Reflected (BoxContains boxFn mesh)
set_option backward.isDefEq.respectTransparency false

theorem sixfold_box_entries {u : Triple} (hu : u∈box) : EntryBounds u := by
  apply entry_bounds_of_two_columns broad_trajectory hu
  intro i j;fin_cases j
  · exact column_d_entries (d_at_actual_endpoint hu) i
  · exact column_k_entries (k_at_actual_endpoint hu) i

theorem exists_sixfold_expander :
    ∃u∈box,residual (Real.pi/6) u=0 ∧ (∀w∈box,residual (Real.pi/6) w=0 → w=u) ∧
      0<rotatingK (seed u) 0 ∧ rotatingK (seed u) (u 2)<0 ∧
      IsClosedRotatingProfile (seed u) (12*u 2) ∧ (∫s in 0..(12*u 2),rotatingK (seed u) s)=2*Real.pi ∧
      ∃X Y : ℝ → ℝ → ℝ,IsPureNormalElasticEvolution (12*u 2) X Y ∧
        (∀s,X 0 s=rotatingX (seed u) s ∧ Y 0 s=rotatingY (seed u) s) ∧
        (∀t,(∫s in 0..(12*u 2),curveSpeed (X t) (Y t) s)=dilationScale t*(12*u 2)) := by
  obtain ⟨u,hu,hzero,unique,closed,turn,evol⟩ := sixfold_evolution_of_enclosures
    (actual_tube_of_chain broad_trajectory) (center_residual_of_chain center_trajectory)
    (fun _ hu => sixfold_box_entries hu)
  have positive := (initial_tube hu (s:=0) (by norm_num)).2.1
  have bounds := endpoint_coordinates broad_trajectory hu
  have endupper : rotatingK (seed u) (u 2)≤ -2.216 := bounds.2.1
  exact ⟨u,hu,hzero,unique,positive,by linarith,closed,turn,evol⟩

#print axioms sixfold_box_entries
#print axioms exists_sixfold_expander
end ClosedSimilarity.AxisReturn.Sixfold.Tape

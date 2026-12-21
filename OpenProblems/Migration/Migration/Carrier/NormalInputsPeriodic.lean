import Migration.Carrier.NormalInputs

/-! # Uniform smoothness and both periods for the two moving input matrices -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

theorem shifts_repeat (r : Cyclic Y) (e : ℝ) :
    Repeats (fun q => shifts Y (e,q)) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro x t a
  have b := r.spatial.spatial.spatial
  simp only [shifts,r.spatial.spatial t a,b t a,b.spatial t a,b.spatial.spatial t a,
    r.spatial.temporal t a]

theorem baseMap_repeat (r : Cyclic Y) (e : ℝ) :
    Repeats (fun q => baseMap Y (e,q)) := by
  constructor
  · intro t a x
    have l : plain Y (e,x+2*π,t,a) = plain Y (e,x,t,a) := by
      funext y
      simp only [plain,matrix_period x]
    exact congrArg (fun f => fderiv ℝ f 0) l
  · intro x t a
    have l : plain Y (e,x,t,a+2*π) = plain Y (e,x,t,a) := by
      funext y
      simp only [plain,r.spatial t a]
    exact congrArg (fun f => fderiv ℝ f 0) l

theorem driftMap_repeat (r : Cyclic Y) (e : ℝ) :
    Repeats (fun q => driftMap Y (e,q)) := by
  constructor
  · intro t a x
    have l : correction Y (e,x+2*π,t,a) = correction Y (e,x,t,a) := by
      funext y
      simp only [correction,matrix_period x,(shifts_repeat r e).fast t a x]
    exact congrArg (fun f => fderiv ℝ f 0) l
  · intro x t a
    have l : correction Y (e,x,t,a+2*π) = correction Y (e,x,t,a) := by
      funext y
      simp only [correction,(shifts_repeat r e).slow x t a]
    exact congrArg (fun f => fderiv ℝ f 0) l

theorem base_coefficient (d : RegularOn Y J) (c : IsCompact J) (r : Cyclic Y) :
    Coefficient J δ (baseMap Y) :=
  coefficient_mk c (fun q h => differential_smooth (plain_smooth (q := q) d h.2)) (baseMap_repeat r)

theorem drift_coefficient (d : RegularOn Y J) (c : IsCompact J) (r : Cyclic Y) :
    Coefficient J δ (driftMap Y) :=
  coefficient_mk c (fun q h => differential_smooth (correction_smooth (q := q) d h.2))
    (driftMap_repeat r)

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.base_coefficient
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.drift_coefficient

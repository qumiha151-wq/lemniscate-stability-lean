import Migration.Carrier.Macro.IntegralProblem

/-! # Spatial multiplication and evolution commute with the inclusion of continuous paths -/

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

variable {A B M H : IntegralData a b →L[ℂ] IntegralData a b}
  {U Y : IntegralData a b →L[ℂ] ContinuousData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}
  {Z : ContinuousData a b →L[ℂ] ContinuousData a b}

theorem spatial_incl (u : SpatialMap D (supTimes a b) L) (v : SpatialMap D (massTimes a b) A)
    (j : Lifts 0 (incl a b) J) (x : ContinuousData a b) : A (J x) = J (L x) := by
  apply data_ext
  intro i
  rw [j.plain]
  apply (v.row (J x) i).unique
  apply ((incl a b).hasSum (u.action x i)).congr_fun
  intro n
  rw [j.raw_map]
  exact timeMul_incl _ _

theorem SolvesC.integral {x f : ContinuousData a b}
    (u : SpatialMap D (supTimes a b) L) (v : SpatialMap D (massTimes a b) A)
    (j : Lifts 0 (incl a b) J) (z : Lifts 2 (ContinuousLinearMap.id ℂ (Paths a b)) Z)
    (e : SolvesC L x f) : SolvesI A (Z x) (J x) (J f) where
  trace i := by rw [j.raw_map,z]; rfl
  evolves i := by
    rw [spatial_incl u v j,← map_add,j.plain,z]
    exact e i

theorem SpatialMap.integral_row (v : SpatialMap D (massTimes a b) A)
    (w : ContinuousData a b) (x : IntegralData a b)
    (h : ∀ j, raw 2 j x = incl a b (get j w)) (i : Slot) :
    HasSum (fun j => incl a b (D.matrix i j * get j w)) (get i (A x)) := by
  apply (v.row x i).congr_fun
  intro j
  rw [h]
  exact (timeMul_incl _ _).symm

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.SolvesC.integral
#print axioms MigrationGeometry.Carrier.Macro.SpatialMap.integral_row

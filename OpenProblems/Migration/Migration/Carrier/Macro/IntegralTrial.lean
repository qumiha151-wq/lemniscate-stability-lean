import Migration.Carrier.Macro.ConsistentSpaces

/-! # The trial solution on integral paths with a continuous trace -/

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

theorem integral_trial (v : SpatialMap D (massTimes a b) A)
    (u : Assembles U (D.trial l))
    (w : Weighted 2 0 B (scaled (massScale a b) (D.trial l)))
    (m : Assembles M (scaled (massScale a b) (D.remainder l)))
    (x : IntegralData a b) : SolvesI A (U x) (B x) (x-M x) := by
  apply integral_cols
  intro j g
  have e (i) : raw 2 i (B (put j g)) = incl a b (get i (U (put j g))) := by
    rw [u i j g,← encoded_zero j g,w i j g]
    rfl
  refine ⟨e,fun i => ?_⟩
  have y : get i (A (B (put j g))) =
      incl a b (D.remainder l i j g - D.damping l i j g) := by
    apply (v.integral_row _ _ e i).unique
    apply ((incl a b).hasSum (D.trial_spatial l i j g)).congr_fun
    intro r
    rw [u r j g]
  have r : get i (M (put j g)) = incl a b (D.remainder l i j g) := m i j g
  rw [u i j g,map_add,map_sub,y,r,get_put,map_sub,← add_sub_assoc,sub_add_cancel]
  exact D.trial_evolves l i j g

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.integral_trial

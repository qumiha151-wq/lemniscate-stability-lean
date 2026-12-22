import Migration.Carrier.Macro.ContinuousProblem

/-! # Apply the column equation to arbitrary continuous data -/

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

theorem SpatialMap.action (h : SpatialMap D (supTimes a b) L)
    (x : ContinuousData a b) (i : Slot) :
    HasSum (fun j => D.matrix i j * raw 2 j x) (get i (L x)) := h.row x i

theorem Weighted.model (p : Weighted 2 0 P (scaled (supScale a b) (D.trial l)))
    (i j : Slot) (x : Paths a b) :
    raw 2 i (P (put j x)) = D.trial l i j (incl a b x) := by
  rw [← encoded_zero j x,p i j x]
  rfl

theorem continuous_trial (h : SpatialMap D (supTimes a b) L)
    (p : Weighted 2 0 P (scaled (supScale a b) (D.trial l)))
    (k : Assembles K (scaled (supScale a b) (D.remainder l)))
    (x : ContinuousData a b) : SolvesC L (P x) (x - K x) := by
  apply continuous_cols
  intro j g i
  have r : get i (L (P (put j g))) = D.remainder l i j (incl a b g) -
      D.damping l i j (incl a b g) := by
    apply (h.action _ _).unique
    apply (D.trial_spatial l i j (incl a b g)).congr_fun
    intro n
    rw [p.model]
  have v : get i (K (put j g)) = D.remainder l i j (incl a b g) := k i j g
  rw [p.model,map_add,map_sub,r,v,get_put,← add_sub_assoc,sub_add_cancel,map_sub,
    apply_ite (incl a b),map_zero]
  exact D.trial_evolves l i j (incl a b g)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.continuous_trial

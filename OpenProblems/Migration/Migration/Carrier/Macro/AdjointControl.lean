import Migration.Carrier.Macro.SystemError

/-! # Verify the lower-order condition for the actual reconstructed periodic fields -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

variable {w : Slot → Paths a b} {e : Bool} {t : Icc a b}

variable {U : Bool → Field a b} {D : Law a b d}

theorem dual_tracks (l : a ≤ b) (p : Terminal l D.matrix w) (s : Spatial w)
    (q : Spatial (adj D.matrix w)) (t : Icc a b) :
    Tracks D (dualField l p s q) w t where
  reads e m := by
    change cf 0 (field l w e t) (-m) = _
    rw [s.field_cf,samples,neg_neg,liftPath_eq]
  deriv j n := by
    change cf 0 (field l (-(adj D.matrix w)) j t) n = _
    rw [q.neg.field_cf,samples,liftPath_eq]
    rfl
  mat := p.sum

theorem Law.controlled (D : Law a b d) (l : a ≤ b) :
    Controlled l D.matrix D.c (-sign false) (-sign true) := by
  obtain ⟨X,_,u⟩ := D.error_bound false
  obtain ⟨Y,_,v⟩ := D.error_bound true
  intro w p s q
  refine ⟨X+Y,fun t h r => ?_⟩
  have k := dual_tracks l p s q ⟨t,Ioo_subset_Icc_self h⟩
  rw [add_mul]
  exact add_le_add (u k r) (v k r)

theorem Law.erase (D : Law a b d) (h : a < b) {W : Slot → Form a b}
    (e : Erases h.le D.matrix W) (s : Decays fun i => ‖W i‖) : W = 0 :=
  erase_zero h D.rate (by rw [neg_sq,sign_sq]) (by rw [neg_sq,sign_sq])
    D.coefficients (D.controlled h.le) e s

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.controlled
#print axioms MigrationGeometry.Carrier.Macro.Law.erase
